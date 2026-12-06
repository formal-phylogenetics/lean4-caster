module

public import Caster.Hudson.AtomPersist
public import Caster.Hudson.QuartetDist
public import Wastral.Length.MSCTimes.VariableLaw

/-!
# The populations along the lineage of a species

The lineage of a species `x` runs, at the height `h`, in the population of the cluster `D ∋ x`
whose branch holds `h` (`mscBranchAt_eq_of_mem`). So the integral of a rate field along the
lineage of `x`, from its leaf up to `m`, is the sum over the clusters containing `x` of the
integrals of their rates over their populations clamped at `m` (`tiling`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics Wastral

namespace Caster.Hudson

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem integral_congr_Ico {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hb : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ ({b} : Set ℝ)ᶜ :=
    compl_mem_ae_iff.2 (measure_singleton b)
  filter_upwards [hb] with x hxb hx
  rw [Set.uIoc_of_le hab] at hx
  exact h x hx.1.le (lt_of_le_of_ne hx.2 fun e => hxb e)

/-- The rate along a lineage is interval integrable when the rates of the populations are. -/
theorem intervalIntegrable_branch (σ : SpeciesTree X) {ρ : MSCRateField X}
    (hρm : ∀ D, Measurable (ρ D)) (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b)
    (S : Finset X) (a b : ℝ) :
    IntervalIntegrable (fun h => ρ (mscBranchAt σ S h) h) volume a b := by
  have hsum : IntervalIntegrable (fun h => ∑ D : Finset X, |ρ D h|) volume a b := by
    have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (univ : Finset (Finset X))
      (f := fun D h => |ρ D h|) fun D _ => (hρi D a b).abs
    convert this using 1
    funext h
    rw [Finset.sum_apply]
  have hm : Measurable fun h => ρ (mscBranchAt σ S h) h :=
    (measurable_rate_mscBranchAt σ S (Ω' := Unit) (ρ := fun _ => ρ)
      fun D => (hρm D).comp measurable_snd).comp
        ((measurable_const (a := ())).prodMk measurable_id)
  refine hsum.mono_fun' hm.aestronglyMeasurable (ae_of_all _ fun h => ?_)
  simp only [Real.norm_eq_abs]
  exact single_le_sum (f := fun D => |ρ D h|) (fun D _ => abs_nonneg _) (mem_univ _)

/-- **The population of a lineage**: at a height in the population of a cluster `D ∋ x`, the
lineage of `x` is in the branch of `D`. -/
theorem mscBranchAt_eq_of_mem (σ : SpeciesTree X) {x : X} {D : Finset X} (hD : D ∈ σ.clusters)
    (hxD : x ∈ D) {h : ℝ} (hbot : speciesHeight σ D ≤ h)
    (htop : D ≠ univ → h < speciesHeight σ D + σ.length D) : mscBranchAt σ {x} h = D := by
  obtain ⟨hM, -, hMh, hmax⟩ := mscBranchAt_spec σ (singleton_nonempty x) hD
    (singleton_subset_iff.2 hxD) hbot
  have hDM : D ⊆ mscBranchAt σ {x} h := hmax D hD (singleton_subset_iff.2 hxD) hbot
  by_contra hne
  have hss : D ⊂ mscBranchAt σ {x} h := ssubset_of_subset_of_ne hDM (Ne.symm hne)
  have hDu : D ≠ univ := by
    rintro rfl
    exact hss.2 (subset_univ _)
  have hP := σ.isHierarchy.parentCluster_mem hD hDu
  have hPM := parentCluster_subset hM hss
  have hPh := speciesHeight_mono σ hPM
  have := speciesHeight_add_length σ hP (σ.isHierarchy.mem_childClusters_parentCluster hD hDu)
  linarith [htop hDu]

/-- The end of the lineage in the population of `D`, up to `m`. -/
def popEnd (σ : SpeciesTree X) (D : Finset X) (m : ℝ) : ℝ :=
  if D = univ then m else min m (speciesHeight σ D + σ.length D)

private theorem clampPop_eq (σ : SpeciesTree X) (D : Finset X) (m : ℝ) :
    clampPop σ D m = max (speciesHeight σ D) (popEnd σ D m) := by
  unfold clampPop popEnd
  split_ifs <;> rfl

private theorem branch_eq_of_lt_popEnd (σ : SpeciesTree X) {x : X} {D : Finset X}
    (hD : D ∈ σ.clusters) (hxD : x ∈ D) {m h : ℝ} (h1 : speciesHeight σ D ≤ h)
    (h2 : h < popEnd σ D m) :
    mscBranchAt σ {x} h = D := by
  refine mscBranchAt_eq_of_mem σ hD hxD h1 fun hu => ?_
  unfold popEnd at h2
  rw [ite_eq_right hu] at h2
  exact h2.trans_le (min_le_right _ _)

private theorem tiling_le (σ : SpeciesTree X) {ρ : MSCRateField X} (hρm : ∀ D, Measurable (ρ D))
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) (x : X) {m : ℝ}
    (hm : speciesHeight σ {x} ≤ m) :
    ∀ (n : ℕ) {D : Finset X}, D.card = n → D ∈ σ.clusters → x ∈ D →
      ∑ C ∈ σ.clusters.filter (fun C => x ∈ C ∧ C ⊆ D),
          ∫ h in speciesHeight σ C..clampPop σ C m, ρ C h =
        ∫ h in speciesHeight σ {x}..popEnd σ D m, ρ (mscBranchAt σ {x} h) h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hn hD hxD
  have hf := intervalIntegrable_branch σ hρm hρi {x}
  by_cases h1 : D.card = 1
  · obtain ⟨z, rfl⟩ := card_eq_one.1 h1
    rw [mem_singleton] at hxD
    subst hxD
    have hfil : σ.clusters.filter (fun C => x ∈ C ∧ C ⊆ {x}) = {{x}} := by
      ext C
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, hz, hC⟩
        exact (subset_singleton_iff.1 hC).resolve_left (ne_empty_of_mem hz)
      · rintro rfl
        exact ⟨σ.singleton_mem x, mem_singleton_self x, subset_rfl⟩
    rw [hfil, sum_singleton, clampPop_eq]
    have hle : speciesHeight σ {x} ≤ popEnd σ {x} m := by
      unfold popEnd
      split_ifs with hu
      · exact hm
      · exact le_min hm (le_add_of_nonneg_right (σ.length_pos _ (σ.singleton_mem x) hu).le)
    rw [max_eq_right hle]
    exact integral_congr_Ico hle fun h h1 h2 => by
      rw [branch_eq_of_lt_popEnd σ (σ.singleton_mem x) (mem_singleton_self x) h1 h2]
  · obtain ⟨B, hB, hxB⟩ := σ.isHierarchy.exists_mem_childClusters (two_le_card_of_ne hD h1) hxD
    have hBc := mem_childClusters.1 hB
    have hBu : B ≠ univ := fun e => not_subset_of_ssubset hBc.2.1 (e ▸ subset_univ D)
    have ihB := ih B.card (hn ▸ card_lt_card hBc.2.1) rfl hBc.1 hxB
    have hfil : σ.clusters.filter (fun C => x ∈ C ∧ C ⊆ D) =
        insert D (σ.clusters.filter (fun C => x ∈ C ∧ C ⊆ B)) := by
      ext C
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hC, hxC, hCD⟩
        by_cases e : C = D
        · exact Or.inl e
        · refine Or.inr ⟨hC, hxC, ?_⟩
          rcases σ.laminar C hC B hBc.1 with h | h | h
          · exact h
          · by_cases eB : C = B
            · exact eB ▸ subset_rfl
            · exact absurd (ssubset_of_subset_of_ne hCD e)
                (hBc.2.2 C hC (ssubset_of_subset_of_ne h (Ne.symm eB)))
          · exact absurd hxB (disjoint_left.1 h hxC)
      · rintro (rfl | ⟨hC, hxC, hCB⟩)
        · exact ⟨hD, hxD, subset_rfl⟩
        · exact ⟨hC, hxC, hCB.trans hBc.2.1.subset⟩
    have hDnot : D ∉ σ.clusters.filter (fun C => x ∈ C ∧ C ⊆ B) := fun h =>
      not_subset_of_ssubset hBc.2.1 (mem_filter.1 h).2.2
    rw [hfil, sum_insert hDnot, ihB]
    have htopB : popEnd σ B m = min m (speciesHeight σ D) := by
      unfold popEnd
      rw [ite_eq_right hBu, speciesHeight_add_length σ hD hB]
    rw [htopB, clampPop_eq]
    by_cases hmD : m ≤ speciesHeight σ D
    · have hpe : popEnd σ D m = m := by
        unfold popEnd
        split_ifs with hu
        · rfl
        · exact min_eq_left (hmD.trans (le_add_of_nonneg_right (σ.length_pos D hD hu).le))
      rw [hpe, max_eq_left hmD, intervalIntegral.integral_same, zero_add, min_eq_left hmD]
    · rw [not_le] at hmD
      have hpe : speciesHeight σ D ≤ popEnd σ D m := by
        unfold popEnd
        split_ifs with hu
        · exact hmD.le
        · exact le_min hmD.le (le_add_of_nonneg_right (σ.length_pos D hD hu).le)
      have hcongr : ∫ h in speciesHeight σ D..popEnd σ D m, ρ D h =
          ∫ h in speciesHeight σ D..popEnd σ D m, ρ (mscBranchAt σ {x} h) h :=
        integral_congr_Ico hpe fun h h1 h2 => by rw [branch_eq_of_lt_popEnd σ hD hxD h1 h2]
      rw [max_eq_right hpe, min_eq_right hmD.le, hcongr, add_comm,
        intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)]

/-- **The populations along a lineage tile it**: for `m` at least the height of the leaf `x`, the
integral of the rate along the lineage of `x` from its leaf up to `m` is the sum, over the clusters
containing `x`, of the integrals of their rates from their bottom up to `m` clamped to their
population. -/
theorem tiling (σ : SpeciesTree X) {ρ : MSCRateField X} (hρm : ∀ D, Measurable (ρ D))
    (hρi : ∀ D a b, IntervalIntegrable (ρ D) volume a b) (x : X) {m : ℝ}
    (hm : speciesHeight σ {x} ≤ m) :
    ∑ C ∈ σ.clusters.filter (x ∈ ·), ∫ h in speciesHeight σ C..clampPop σ C m, ρ C h =
      ∫ h in speciesHeight σ {x}..m, ρ (mscBranchAt σ {x} h) h := by
  have := tiling_le σ hρm hρi x hm _ rfl σ.univ_mem (mem_univ x)
  have hpe : popEnd σ univ m = m := by
    unfold popEnd
    rw [ite_eq_left rfl]
  rw [hpe] at this
  rw [← this]
  exact sum_congr (filter_congr fun C _ => ⟨fun h => ⟨h, subset_univ C⟩, fun h => h.1⟩)
    fun _ _ => rfl

end Caster.Hudson
