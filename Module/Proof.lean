import Std

/-!
A discrete model of two overlapping observation regions. Entropy is measured
in natural-number units. The overlap term is a certified amount of duplicated
information, and each local control barrier bounds the corresponding local
entropy by its control budget.

The gluing and entropy laws are assumptions of the model; the theorem derives
a global bound from them.

This code has not been compiled in the current environment, which does not
provide a Lean compiler or a client workspace editing tool.
-/

namespace SheafControl

structure TwoRegionSheaf where
  Left : Type
  Right : Type
  Overlap : Type
  Global : Type
  restrictLeft : Global → Left
  restrictRight : Global → Right
  leftOverlap : Left → Overlap
  rightOverlap : Right → Overlap
  compatible_restrictions : ∀ g,
    leftOverlap (restrictLeft g) = rightOverlap (restrictRight g)
  glue : ∀ l r, leftOverlap l = rightOverlap r → Global
  glue_left : ∀ l r h, restrictLeft (glue l r h) = l
  glue_right : ∀ l r h, restrictRight (glue l r h) = r
  ext : ∀ g h,
    restrictLeft g = restrictLeft h →
    restrictRight g = restrictRight h → g = h

structure EntropyModel (S : TwoRegionSheaf) where
  leftEntropy : S.Left → Nat
  rightEntropy : S.Right → Nat
  overlapEntropy : S.Overlap → Nat
  globalEntropy : S.Global → Nat
  /-- The overlap information is counted in both local entropies. -/
  overlap_le_left : ∀ l,
    overlapEntropy (S.leftOverlap l) ≤ leftEntropy l
  overlap_le_right : ∀ r,
    overlapEntropy (S.rightOverlap r) ≤ rightEntropy r
  /-- A discrete inclusion-exclusion upper bound. -/
  entropy_bound : ∀ g,
    globalEntropy g + overlapEntropy (S.leftOverlap (S.restrictLeft g)) ≤
      leftEntropy (S.restrictLeft g) + rightEntropy (S.restrictRight g)

structure LocalBarrier (S : TwoRegionSheaf) (E : EntropyModel S) where
  leftBudget : Nat
  rightBudget : Nat
  leftSafe : S.Left → Prop
  rightSafe : S.Right → Prop
  leftBound : ∀ l, leftSafe l → E.leftEntropy l ≤ leftBudget
  rightBound : ∀ r, rightSafe r → E.rightEntropy r ≤ rightBudget

/-- Compatible safe local sections glue uniquely, and the global entropy plus
    the overlap contribution is bounded by the sum of the control budgets. -/
theorem safe_gluing_entropy_bound
    (S : TwoRegionSheaf) (E : EntropyModel S) (B : LocalBarrier S E)
    (l : S.Left) (r : S.Right)
    (hcompat : S.leftOverlap l = S.rightOverlap r)
    (hl : B.leftSafe l) (hr : B.rightSafe r) :
    ∃ g : S.Global,
      S.restrictLeft g = l ∧
      S.restrictRight g = r ∧
      (∀ g' : S.Global,
        S.restrictLeft g' = l → S.restrictRight g' = r → g' = g) ∧
      E.globalEntropy g + E.overlapEntropy (S.leftOverlap l) ≤
        B.leftBudget + B.rightBudget := by
  let g := S.glue l r hcompat
  have hgl : S.restrictLeft g = l := S.glue_left l r hcompat
  have hgr : S.restrictRight g = r := S.glue_right l r hcompat
  have hentropy := E.entropy_bound g
  rw [hgl, hgr] at hentropy
  have hleft := B.leftBound l hl
  have hright := B.rightBound r hr
  refine ⟨g, hgl, hgr, ?_, ?_⟩
  · intro g' hleft' hright'
    apply S.ext g' g
    · rw [hleft', hgl]
    · rw [hright', hgr]
  · omega

/-- If the overlap carries at least k units of information, those units can
    be subtracted from the combined budget. -/
theorem entropy_with_overlap_credit
    (S : TwoRegionSheaf) (E : EntropyModel S) (B : LocalBarrier S E)
    (l : S.Left) (r : S.Right)
    (hcompat : S.leftOverlap l = S.rightOverlap r)
    (hl : B.leftSafe l) (hr : B.rightSafe r)
    (k : Nat) (hk : k ≤ E.overlapEntropy (S.leftOverlap l)) :
    ∃ g : S.Global,
      S.restrictLeft g = l ∧ S.restrictRight g = r ∧
      E.globalEntropy g ≤ B.leftBudget + B.rightBudget - k := by
  rcases safe_gluing_entropy_bound S E B l r hcompat hl hr with
    ⟨g, hgl, hgr, _hunique, hbound⟩
  refine ⟨g, hgl, hgr, ?_⟩
  omega

end SheafControl