import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.JointPlaces
import Gln.GaussianModel.AllRanks.HodgeSign.Variety
import Gln.GaussianModel.AllRanks.HodgeSign.Main02

namespace FormsAsCovers.Graph.Joined
open GaussianFoundations Filter Grand Grand.Toric Grand.Place
open Chow (of)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (J : Joined L n)

theorem hasPowers : Sign.HasPowers J.numbers := Sign.hasPowers (K := Laurent.Op J.k.lin) fun s =>
  let ⟨E, _, _, f, X, _, _, sub, e, _⟩ := J.variety s
  ⟨E, _, _, f, X, sub, 1, one_ne_zero, by rw [e, one_smul]⟩

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

theorem isSteady : Sign.IsSteady J.numbers := fun φ k u => ⟨J.numbers.num (of (seg φ) * ∏ i, of (seg (u i))), fun t m => by
  have x : ∏ i, of (seg (u i)) ∈ nef _ := prod_mem fun _ _ => of_mem_nef (isPolytope_seg _)
  have a := (isToric_seg (t • φ)).sub (isToric_seg φ)
  have z := J.livesOn (D := fun _ => (seg (t • φ) - seg φ)⁺) (fun _ => a.posPart) (fun _ => posPart_nonneg _) antitone_const (by
    rintro _ ⟨p, rfl⟩
    have : p.val (t • φ) = t * p.val φ := by simp [Pair.val, mul_add]
    refine tendsto_const_nhds_iff.2 (max_eq_right (sub_nonpos.2 (max_le ?_ (le_max_right ..))))
    exact this.trans_le ((mul_le_mul_of_nonneg_left (le_max_left _ 0) m.1).trans (mul_le_of_le_one_left (le_max_right ..) m.2))) x
  have := (num_mono J.numbers a a.posPart (le_posPart _) x).trans_eq (tendsto_const_nhds_iff.1 z)
  rwa [Chow.of_sub (isToric_seg _) (isToric_seg _), sub_mul, map_sub, sub_nonpos] at this⟩

theorem signed : J.numbers.Signed := Sign.signed (fieldRank_pos n) J.hasPowers J.isSteady

end FormsAsCovers.Graph.Joined
