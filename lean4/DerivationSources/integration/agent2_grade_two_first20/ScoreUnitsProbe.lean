import ReviewCountermodels
open RelationalRSI
def two : RelationalCarrier where
  carrierBound := 2
  carrierBound_pos := by decide
def model (s : Nat) : RelationalModel two where
  stateIndex := ⟨0, by decide⟩
  internalEvaluation := s
  communicativeSignature := 9
  isRefused := false
example : RelationalAlignment two (model 0) 9 ∧ RelationalAlignment two (model 1) 9 := by
  exact ⟨⟨rfl, rfl, by dsimp [IsGoodhartDecoupled, two, model]; decide⟩, ⟨rfl, rfl, by dsimp [IsGoodhartDecoupled, two, model]; decide⟩⟩
example : ¬RelationalAlignment two (model 100) 9 ∧ ¬RelationalAlignment two (model 101) 9 := by
  exact ⟨fun h => h.2.2 (by dsimp [IsGoodhartDecoupled, two, model]; decide), fun h => h.2.2 (by dsimp [IsGoodhartDecoupled, two, model]; decide)⟩
#print axioms ReviewCountermodels.succ_is_structurally_aligned
