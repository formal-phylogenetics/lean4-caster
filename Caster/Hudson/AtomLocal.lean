module

public import Caster.Hudson.AtomQuartet

/-!
# Two populations side by side in the chain

In the balanced quartet tree, the populations above the two cherries run side by side, each on the
atoms of its cherry. The chain composes them one after the other (`pairValue`); the species tree
enters the root population with the least of the labels leaving them (`cfgMin`). For a set `A₁` of
two atoms and its complement `A₂`, the transfer of the population of `A₂` from every atom alone,
read through the least labels with a configuration `c` reached from every atom alone by the moves
of `A₁`, is its transfer from `c` (`popOp_side_by_side`).
-/

@[expose] public noncomputable section

open Finset

namespace Caster.Hudson.PairUnit

/-- The configuration in which the atoms of `A` are on one lineage, the others alone. -/
def mergeAll (A : Finset (Fin 4)) : Cfg := fun a => if h : a ∈ A then A.min' ⟨a, h⟩ else a

/-! ### Transporting the chain along a map of the configurations -/

section Transport

variable {A : Finset (Fin 4)} {R : ℝ} {S : Cfg → Prop} {φ : Cfg → Cfg}

private theorem iter_transport (hS : EvClosed A S)
    (hφ : ∀ (g : Cfg → ℝ) (k : ℝ) (b : Cfg), S b → kernel A A R k (g ∘ φ) b =
      kernel A A R k g (φ b)) (k : ℝ) :
    ∀ (n : ℕ) (g : Cfg → ℝ) (b : Cfg), S b →
      (kernel A A R k)^[n] (g ∘ φ) b = (kernel A A R k)^[n] g (φ b)
  | 0, _, _, _ => rfl
  | n + 1, g, b, hb => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      iter_congr (g := (kernel A A R k g) ∘ φ) hS (fun b' hb' => hφ g k b' hb') n hb]
    exact iter_transport hS hφ k n _ b hb

private theorem segOp_transport (hS : EvClosed A S)
    (hφ : ∀ (g : Cfg → ℝ) (k : ℝ) (b : Cfg), S b → kernel A A R k (g ∘ φ) b =
      kernel A A R k g (φ b)) (k x : ℝ) (g : Cfg → ℝ) {b : Cfg} (hb : S b) :
    segOp A A R k x (g ∘ φ) b = segOp A A R k x g (φ b) := by
  unfold segOp
  exact tsum_congr fun n => by rw [iter_transport hS hφ k n g b hb]

private theorem popOp_congr_on (hS : EvClosed A S) (lam : ℝ) :
    ∀ (ss : List Seg) {f g : Cfg → ℝ}, (∀ b, S b → f b = g b) → ∀ {b : Cfg}, S b →
      popOp A lam R ss f b = popOp A lam R ss g b
  | [], _, _, hfg, _, hb => hfg _ hb
  | s :: ss, _, _, hfg, _, hb => by
    rw [popOp, popOp]
    exact segOp_congr hS (fun b' hb' => popOp_congr_on hS lam ss hfg hb') hb

private theorem popOp_transport (hS : EvClosed A S)
    (hφ : ∀ (g : Cfg → ℝ) (k : ℝ) (b : Cfg), S b → kernel A A R k (g ∘ φ) b =
      kernel A A R k g (φ b)) (lam : ℝ) :
    ∀ (ss : List Seg) (g : Cfg → ℝ) {b : Cfg}, S b →
      popOp A lam R ss (g ∘ φ) b = popOp A lam R ss g (φ b)
  | [], _, _, _ => rfl
  | s :: ss, g, b, hb => by
    rw [popOp, popOp, segOp_congr (g := (popOp A lam R ss g) ∘ φ) hS
      (fun b' hb' => popOp_transport hS hφ lam ss g hb') hb]
    exact segOp_transport hS hφ _ _ _ hb

end Transport

/-! ### Two populations side by side -/

/-- What the chain needs of two complementary sets of atoms `A₁`, `A₂`, checked on the
configurations their moves reach. -/
def SideOK (A₁ A₂ : Finset (Fin 4)) : Prop :=
  (∀ b ∈ ({Cfg.init, mergeAll A₂} : Finset Cfg),
    mergePairs A₂ (cfgMin (mergeAll A₁) b) = mergePairs A₂ b ∧
    splitLabels A₂ (cfgMin (mergeAll A₁) b) = splitLabels A₂ b ∧
    apart A₂ (cfgMin (mergeAll A₁) b) = apart A₂ b ∧
    (∀ p ∈ mergePairs A₂ b, mergeCfg (cfgMin (mergeAll A₁) b) p =
      cfgMin (mergeAll A₁) (mergeCfg b p)) ∧
    (∀ l ∈ splitLabels A₂ b, splitCfg (cfgMin (mergeAll A₁) b) l =
      cfgMin (mergeAll A₁) (splitCfg b l)) ∧
    (∀ p ∈ mergePairs A₂ b, mergeCfg b p ∈ ({Cfg.init, mergeAll A₂} : Finset Cfg)) ∧
    (∀ l ∈ splitLabels A₂ b, splitCfg b l ∈ ({Cfg.init, mergeAll A₂} : Finset Cfg)) ∧
    cfgMin Cfg.init b = b) ∧
  (∀ b ∈ ({Cfg.init, mergeAll A₁} : Finset Cfg),
    (∀ p ∈ mergePairs A₁ b, mergeCfg b p ∈ ({Cfg.init, mergeAll A₁} : Finset Cfg)) ∧
    (∀ l ∈ splitLabels A₁ b, splitCfg b l ∈ ({Cfg.init, mergeAll A₁} : Finset Cfg))) ∧
  cfgMin (mergeAll A₁) Cfg.init = mergeAll A₁

set_option synthInstance.maxSize 4096 in
instance (A₁ A₂ : Finset (Fin 4)) : Decidable (SideOK A₁ A₂) := by
  unfold SideOK
  infer_instance

set_option maxRecDepth 100000 in
private theorem sideOK : ∀ A₁ : Finset (Fin 4), A₁.card = 2 → SideOK A₁ (univ \ A₁) := by
  decide +kernel

/-- **Two populations side by side**: for two atoms `A₁` and the others `A₂`, the transfer of
`A₂` from every atom alone, read through the least labels with a configuration reached by the
moves of `A₁`, is the transfer of `A₂` from that configuration; so the two populations composed
side by side are the chain's composition. -/
theorem popOp_side_by_side {A₁ : Finset (Fin 4)} (hA : A₁.card = 2) (lam R : ℝ)
    (ss₁ ss₂ : List Seg) (g : Cfg → ℝ) :
    popOp A₁ lam R ss₁ (fun c => popOp (univ \ A₁) lam R ss₂ (fun c' => g (cfgMin c c'))
      Cfg.init) Cfg.init =
      popOp A₁ lam R ss₁ (popOp (univ \ A₁) lam R ss₂ g) Cfg.init := by
  obtain ⟨h2, h1, hφ0⟩ := sideOK A₁ hA
  set A₂ := univ \ A₁
  set S₂ : Cfg → Prop := fun b => b ∈ ({Cfg.init, mergeAll A₂} : Finset Cfg)
  set S₁ : Cfg → Prop := fun b => b ∈ ({Cfg.init, mergeAll A₁} : Finset Cfg)
  have hS₂ : EvClosed A₂ S₂ := fun b hb => ⟨(h2 b hb).2.2.2.2.2.1, (h2 b hb).2.2.2.2.2.2.1⟩
  have hS₁ : EvClosed A₁ S₁ := fun b hb => h1 b hb
  have hker : ∀ (f : Cfg → ℝ) (k : ℝ) (b : Cfg), S₂ b →
      kernel A₂ A₂ R k (f ∘ cfgMin (mergeAll A₁)) b =
        kernel A₂ A₂ R k f (cfgMin (mergeAll A₁) b) := by
    intro f k b hb
    obtain ⟨hm, hs, ha, hmc, hsc, -, -, -⟩ := h2 b hb
    have e1 : ∑ p ∈ mergePairs A₂ b, f (cfgMin (mergeAll A₁) (mergeCfg b p)) =
        ∑ p ∈ mergePairs A₂ b, f (mergeCfg (cfgMin (mergeAll A₁) b) p) :=
      sum_congr rfl fun p hp => by rw [hmc p hp]
    have e2 : ∑ l ∈ splitLabels A₂ b, f (cfgMin (mergeAll A₁) (splitCfg b l)) =
        ∑ l ∈ splitLabels A₂ b, f (splitCfg (cfgMin (mergeAll A₁) b) l) :=
      sum_congr rfl fun l hl => by rw [hsc l hl]
    simp only [kernel_eq, totRate, hm, hs, ha, Function.comp_apply, e1, e2]
  have hinit : S₂ Cfg.init := by simp [S₂]
  refine popOp_congr_on hS₁ lam ss₁ (fun c hc => ?_) (by simp [S₁])
  rcases mem_insert.1 hc with rfl | hc
  · exact popOp_congr_on hS₂ lam ss₂ (fun b hb => by rw [(h2 b hb).2.2.2.2.2.2.2]) hinit
  · rw [mem_singleton.1 hc]
    have := popOp_transport hS₂ hker lam ss₂ g hinit
    rw [hφ0] at this
    exact this

end Caster.Hudson.PairUnit
