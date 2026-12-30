import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.RankOneSurface
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Main

namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand Grand.Count Grand.Lower FarHeightComposite
open scoped Classical

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (rank : frank n = 1)
include rank

theorem exists_shape (μ) : ∃ 𝓖 : Grand.Setting L n, ∀ s ∈ 𝓖.sights, ∃ H, s = second H ∨ s = first μ H := by
  obtain ⟨A, c, e, -⟩ := exists_small (matrices L) n
  obtain ⟨M, legs⟩ := FormsAsCovers.Graph.exists_legs μ e
  obtain ⟨ζ, leg, even, h⟩ := exists_zeta L n
  have back : Test.realPartFourierTransform ζ.exponentFieldMirror.val = ζ := congrArg Exponent.val even
  have one := (FormsAsCovers.Graph.low_empty L n).succ (s := second A) (legs.leg 0) (legs.finite 0) (legs.zero 0) ((h A).2.2 c e) even (by simp)
  have two := one.succ (s := first μ A) (ζ := ζ.exponentFieldMirror) (legs.leg 1) (legs.finite 1) (by simpa [FarHeightComposite.heights] using legs.apart 0 1 (by simp))
    (((h A).2.2 c e).imp fun D h => ⟨h.1, fun j => by simpa only [Scalars.comp_apply, map_nsmul, Operator.fmirror_apply, back] using h.2 j⟩)
    (by rw [even]) ((forall_mem_insert ..).2 ⟨(h A).1, by simp⟩)
  obtain ⟨𝓖, e, -⟩ := Low.exists_setting ((by omega : 0 + 1 + 1 = 2 * frank n) ▸ two) (Sht.tameData L n) ⟨_, .inl rfl, leg⟩ subset_rfl Set.countable_empty
  exact ⟨𝓖, fun s m => ⟨A, by simpa [e, or_comm] using m⟩⟩

theorem num_map_one (𝓖 : Grand.Setting L n) {h : GL (Fin n) 𝔸} (lin : h ∈ linearGL n) (x) :
    𝓖.numbers.num (Chow.map (DistribSMul.toAddMonoidHom _ h) x) = 𝔸.absDet h * 𝓖.numbers.num x := by
  obtain ⟨𝓗, shape⟩ := exists_shape (L := L) rank (Classical.arbitrary _)
  have big (S) : ∃ 𝓖 : Grand.Setting L n, S ⊆ 𝓖.sights := (FormsAsCovers.Graph.exists_setting S Set.countable_empty).imp fun _ => And.left
  obtain ⟨c, -, e⟩ := proportional 𝓖 𝓗 big
  have := LinearMap.congr_fun (num_comap 𝓗 big shape lin) x
  rw [show 𝔸.absDet h ^ frank n = 𝔸.absDet h by rw [rank, pow_one]] at this
  simp only [Numbers.comap_num, e, LinearMap.smul_apply, smul_eq_mul] at this ⊢
  rw [this, mul_left_comm]

end FormsAsCovers.Summit.Cover
