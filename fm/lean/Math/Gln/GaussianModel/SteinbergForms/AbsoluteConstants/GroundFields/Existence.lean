import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.Limit
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.PlacesAndEmbeddings

namespace SteinbergForms
open GaussianFoundations SteinbergRankThree SteinbergRankThree.Half Filter MeasureTheory GroundFieldExtension
open GaussianFoundations.Motives (Qbar)

variable [SteinbergRankThree.Datum] {O : Origin}

theorem exists_joinable (S : O.Stretch) {𝒱 : Ultrafilter ℕ} (free : (𝒱 : Filter ℕ) ≤ atTop) {F : Type} [Field F] [NumberField F] (i : F →+* Qbar)
    (φ : F →+* Cl) {s : Set (RankTest S.L)} (c : s.Countable) :
    ∃ 𝔊 : GroundField S 𝒱, 𝔊.AbsoluteConstantsInExtension ∧ KeepsRanks (fun Y => 𝔊.point Y) s ∧ 𝔊.deep.num.comp i = φ := by
  obtain ⟨P, pos, o, A, num⟩ := exists_selecting O.W Nat.hyperfilter_le_atTop O.dvd i (exists_prime φ).choose_spec
  obtain ⟨C, -, keeps⟩ := exists_choice S (ne_bot_of_le_ne_bot (by simp) pos) (P := P) (𝓖 := 𝓟 {x | x.2 ∈ P}) (mem_principal_self _)
    (fun G g => .of_forall fun n => measure_mono fun v m => @g (n, v) m) c
  obtain ⟨𝔊, same, -, ranks, joins⟩ := C.exists_ground A free
  refine ⟨𝔊, fun k _ _ _ e abs => ?_, ranks s keeps, RingHom.ext fun a => (same (i a)).elim fun v h => h.symm.trans (num v a)⟩
  obtain ⟨𝔊', hom, ⟨l⟩⟩ := joins fun v => (nonempty_joint abs (o v).1 (A v)).some
  exact ⟨𝔊', hom, ⟨l.toContains⟩⟩

end SteinbergForms
