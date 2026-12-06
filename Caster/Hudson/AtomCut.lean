module

public import Caster.Hudson.PairUnit.Offset

/-!
# A population cut at an offset

The segments of a population up to the offset `v` (`cutUntil`): the transfer from an offset `u ≤ v`
of the cut segments, followed by the transfer from `v` of the whole population, is the transfer
from `u` of the whole population (`remOp_cutUntil`), and the cut segments have the rates of the
population below `v` (`segRateD_cutUntil`).
-/

@[expose] public noncomputable section

open Finset
open Caster.Hudson.PairUnit

namespace Caster.Hudson

/-- The segments of a population up to the offset `v`. -/
def cutUntil : List Seg → ℝ → List Seg
  | [], _ => []
  | s :: ss, v => if v ≤ s.1 then [(v, s.2)] else s :: cutUntil ss (v - s.1)

theorem segsValid_cutUntil : ∀ {ss : List Seg}, SegsValid ss → ∀ {v : ℝ}, 0 ≤ v →
    SegsValid (cutUntil ss v)
  | [], _, _, _ => fun _ h => by simp [cutUntil] at h
  | s :: ss, hss, v, hv => by
    have hs := hss s List.mem_cons_self
    have htail : SegsValid ss := fun t ht => hss t (List.mem_cons_of_mem _ ht)
    unfold cutUntil
    split_ifs with h
    · intro t ht
      rw [List.mem_singleton] at ht
      subst ht
      exact ⟨hv, hs.2⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hs
      · exact segsValid_cutUntil htail (by linarith) t ht

theorem segLength_cutUntil : ∀ {ss : List Seg}, SegsValid ss → ∀ {v : ℝ}, 0 ≤ v →
    v ≤ segLength ss → segLength (cutUntil ss v) = v
  | [], _, v, hv, hvl => by
    simp only [segLength, List.map_nil, List.sum_nil] at hvl
    simp [cutUntil, segLength, le_antisymm hvl hv]
  | s :: ss, hss, v, hv, hvl => by
    have htail : SegsValid ss := fun t ht => hss t (List.mem_cons_of_mem _ ht)
    unfold cutUntil
    split_ifs with h
    · simp [segLength]
    · rw [segLength_cons] at hvl ⊢
      rw [segLength_cutUntil htail (by linarith) (by linarith)]
      ring

/-- The cut segments have the rates of the population below the cut. -/
theorem segRateD_cutUntil_eq : ∀ (ss : List Seg) {v u : ℝ}, 0 ≤ u → u < v → v ≤ segLength ss →
    SegsValid ss → ∀ d d' : ℝ, segRateD d (cutUntil ss v) u = segRateD d' ss u
  | [], v, u, hu0, huv, hvl, _, d, d' => by
    simp only [segLength, List.map_nil, List.sum_nil] at hvl
    exact absurd (lt_of_lt_of_le huv hvl) (not_lt.2 hu0)
  | s :: ss, v, u, hu0, huv, hvl, hss, d, d' => by
    have htail : SegsValid ss := fun t ht => hss t (List.mem_cons_of_mem _ ht)
    unfold cutUntil
    split_ifs with h
    · simp only [segRateD, show u < v from huv, ite_true, show u < s.1 from lt_of_lt_of_le huv h]
    · simp only [segRateD]
      split_ifs with hu
      · rfl
      · rw [segLength_cons] at hvl
        exact segRateD_cutUntil_eq ss (by linarith) (by linarith) (by linarith) htail d d'

/-- **Cutting a population**: the transfer from `u ≤ v` of the segments up to `v`, followed by the
transfer from `v` of the population, is the transfer from `u` of the population. -/
theorem remOp_cutUntil {A : Finset (Fin 4)} {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    ∀ {ss : List Seg}, SegsValid ss → ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ segLength ss →
      ∀ f : Cfg → ℝ,
        remOp A lam R (cutUntil ss v) u (remOp A lam R ss v f) = remOp A lam R ss u f
  | [], _, u, v, hu, huv, hvl, f => by
    simp only [segLength, List.map_nil, List.sum_nil] at hvl
    simp only [cutUntil]
    rfl
  | s :: ss, hss, u, v, hu, huv, hvl, f => by
    have hs := hss s List.mem_cons_self
    have htail : SegsValid ss := fun t ht => hss t (List.mem_cons_of_mem _ ht)
    have hc : 0 ≤ lam * s.2 := mul_nonneg hlam hs.2
    unfold cutUntil
    split_ifs with h
    · -- the cut is inside the first segment
      by_cases huv' : u < v
      · rw [remOp_cons_of_lt huv', remOp_cons_of_lt (lt_of_lt_of_le huv' h)]
        simp only [popOp]
        by_cases hvs : v < s.1
        · rw [remOp_cons_of_lt hvs, ← segOp_add_length hR hc]
          congr 1
          ring
        · have hv : v = s.1 := le_antisymm h (not_lt.1 hvs)
          rw [remOp_cons_of_le (le_of_eq hv.symm), hv, sub_self, remOp_zero htail]
      · have hv : u = v := le_antisymm huv (not_lt.1 huv')
        subst hv
        rw [remOp_cons_of_le (le_refl _), sub_self]
        rfl
    · -- the cut is beyond the first segment
      push Not at h
      rw [remOp_cons_of_le h.le]
      rw [segLength_cons] at hvl
      by_cases hus : u < s.1
      · rw [remOp_cons_of_lt hus, remOp_cons_of_lt hus]
        congr 1
        have := remOp_cutUntil (A := A) hlam hR htail (u := 0) (v := v - s.1) le_rfl
          (by linarith) (by linarith) f
        rw [remOp_zero (segsValid_cutUntil htail (by linarith)), remOp_zero htail] at this
        exact this
      · push Not at hus
        rw [remOp_cons_of_le hus, remOp_cons_of_le hus]
        exact remOp_cutUntil hlam hR htail (by linarith) (by linarith) (by linarith) f

end Caster.Hudson
