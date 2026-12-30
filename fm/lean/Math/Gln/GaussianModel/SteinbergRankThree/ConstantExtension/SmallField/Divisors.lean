import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.DivisorImages.LatticeGroup
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.RankOneReduction

namespace SteinbergRankThree.Constants.Small.Images
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub Maass Filter MeasureTheory

theorem map_turn_comm {Ω : Lin} {ι : Type} [Finite ι] {T : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking T) (top : T.map .fst = ⊤) (f : Mat ι Unit) (X : Ω.Sub ι) :
    (turn T X).map f = pack T (X.map f) := by
  obtain ⟨θ, e⟩ := exists_addEquiv p top
  have n (x : ι → Ω.M) : f.app (fun i => θ (x i)) = fun i => θ (f.app x i) := funext fun i => by simpa using Mat.app_natural f θ.toAddMonoidHom x i
  have m (y) : y ∈ turn T X ↔ ∃ x ∈ X, (fun i => θ (x i)) = y := by simp [mem_turn, e, funext_iff, eq_comm]
  ext y
  simp only [Lin.Sub.mem_map, m, exists_exists_and_eq_and, n, mem_pack]
  simp [e, funext_iff, Unique.forall_iff, eq_comm]

variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {T : L.Sub (Unit ⊕ Unit)}

theorem sheaf_map_of_le {f : Mat ι κ} (n : Neutral Y) (b : Bdl X) (l : X ≤ Y) (k : Y ⊓ (X.map f).comap f ≤ X) : sheaf (X.map f) = (sheaf X).map f := by
  refine le_antisymm (fun y m => ?_) (le_sheaf (Bdl.map b) (by rw [Hom.map_map, sat_sheaf b]))
  obtain ⟨x, h, rfl⟩ := Lin.Sub.mem_map.1 ((sheaf_map f n).le (sheaf_mono (Bdl.map n.1) (Lin.Sub.map_mono f l) m))
  have := sheaf_mono b k
  rw [sheaf_inf n.1 (by in_class), sheaf_comap _ (Bdl.map b)] at this
  exact Lin.Sub.mem_map.2 ⟨x, this ⟨h, m⟩, rfl⟩

section
variable (p : IsPacking T) (n : Neutral T)
include p n

theorem sheaf_turn (b : Bdl X) : sheaf (turn T X) = turn (sheaf T) (sheaf X) := by
  have m : Neutral (packAlong ι T) := Neutral.packAlong n
  have b' : Bdl (X.left Unit) := Bdl.left b
  have e : sheaf (packAlong ι T) = packAlong ι (sheaf T) := (sheaf_inter fun _ => Bdl.comap n.1).trans (by simp only [sheaf_comap _ n.1, packAlong])
  rw [turn, pack, sheaf_map_of_le m (Bdl.inf m.1 (Bdl.comap b')) inf_le_left, sheaf_inf m.1 (Bdl.comap b'), sheaf_comap _ b', sheaf_left b, e]
  · rfl
  intro x m
  simp only [Lin.Sub.mem_inf, Lin.Sub.mem_comap, Lin.Sub.mem_map, Mat.pull_app] at m ⊢
  obtain ⟨h, y, ⟨h', k⟩, q⟩ := m
  have : (fun i => x (.inl i)) = fun i => y (.inl i) :=
    ((p.along ι).eq_iff ((Sum.elim_comp_inl_inr x).symm ▸ h) ((Sum.elim_comp_inl_inr y).symm ▸ h')).2 q.symm
  exact ⟨h, this ▸ k⟩

theorem sheaf_map_fst : (sheaf T).map .fst = ⊤ := by rw [← sheaf_map _ n, map_fst_eq_top p, sheaf_top]

theorem graph_map_fst (I : L.Sheaf Unit) : (sheaf T ⊓ I.comap .fst).map .fst = I := by rw [map_inf_comap, sheaf_map_fst p n, top_inf_eq]

theorem height_pack (I : L.Sheaf Unit) : height (pack (sheaf T) I) = height I := by
  have e := congrArg height (graph_map_fst p n I)
  rw [height_map_eq fun x m e => (p.sheaf n).functional.le ⟨(mem_inf.1 m).1, e⟩] at e
  rw [pack, height_map_eq fun x m e => (p.sheaf n).injective.le ⟨(mem_inf.1 m).1, e⟩, e]

theorem corank_pack_sheaf (I : L.Sheaf Unit) : sheafCorank (pack (sheaf T) I) = sheafCorank I := by
  have e : turn T (sat I) = pack T (sat I) := by simpa using map_turn_comm p (map_fst_eq_top p) 1 (sat I)
  rw [sheafCorank, Hom.map_pack, sat_sheaf n.1, ← e, rk_turn p, sheafCorank]

theorem tail_pack [Places L] (I : L.Sheaf Unit) (v a) : tail (pack (sheaf T) I) v a = tail I v a := by
  have e := tail_map_of_neutral (F := sheaf T ⊓ I.comap .fst) .snd n inf_le_left ((p.sheaf n).injective.trans_le bot_le) v a
  rwa [← tail_map_of_neutral .fst n inf_le_left ((p.sheaf n).functional.trans_le bot_le), graph_map_fst p n, ← pack, corank_pack_sheaf p n, sub_left_inj] at e

end

variable [Places L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {J : L.Place → ℝ}

theorem eventually_images {I : L.Sheaf Unit} : images N.field.toClass I →
    ∃ T, IsPacking T ∧ Neutral T ∧ ∀ᶠ 𝔽 : SmallField N in atTop, images 𝔽.field.toClass (pack (κ := Unit) (sheaf T) I) := by
  rintro ⟨κ, _, X, f, x, b, rfl⟩
  obtain ⟨T, n, -, p, o⟩ := RankTwoForms.exists_merge (fun _ : Unit => X) Set.countable_empty (Set.notMem_empty (Classical.arbitrary _))
  exact ⟨T, p, n, (SmallField.eventually_mem (N.act.turn_mem n x) (Set.toFinite _) (o ())).mono fun 𝔽 m =>
    ⟨κ, _, _, f, m, Bdl.turn n.1 b, by rw [sheaf_turn p n b, map_turn_comm (p.sheaf n) (sheaf_map_fst p n)]⟩⟩

theorem eventually_regular : Regular N.field J → ∀ᶠ 𝔽 : SmallField N in atTop, Regular 𝔽.field J := by
  rintro ⟨I, m, h⟩
  choose T p n e using fun k => eventually_images (m k)
  refine (eventually_countable_forall.2 e).mono fun 𝔽 e => ⟨_, e, h.integrable, h.nonneg, ?_, ?_, ?_⟩
  · simpa only [corank_pack_sheaf (p _) (n _)] using h.cork
  · simpa only [lenMod, lenTo, tail_pack (p _) (n _)] using h.lenMod
  · simpa only [height_pack (p _) (n _)] using h.height

theorem eventually_signed (h : Signed N.field J) : ∀ᶠ 𝔽 : SmallField N in atTop, Signed 𝔽.field J := by
  choose U V u v e using fun n : ℕ => h.near _ (Nat.one_div_pos_of_nat (n := n))
  refine (eventually_countable_forall.2 fun n => (eventually_regular (u n)).and (eventually_regular (v n))).mono fun 𝔽 r => ⟨h.integrable, fun ε p => ?_⟩
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  exact ⟨_, _, (r n).1, (r n).2, (e n).trans l⟩

theorem eventually_isImage {V : L.Div} (h : IsImage N.field V J) : ∀ᶠ 𝔽 : SmallField N in atTop, IsImage 𝔽.field V J := by
  refine (eventually_countable_forall.2 fun r : ℚ => eventually_signed (h.signed r)).mono fun 𝔽 s =>
    ⟨h.nonneg, h.integral, fun t => Constants.Images.signed_closed (h.signed t).integrable fun ε p => ?_, fun _ _ x y => h.le (𝔽.le x) (𝔽.le y)⟩
  obtain ⟨r, l⟩ := exists_rat_near t p
  exact ⟨_, s r, by simpa [← sub_mul, abs_of_nonneg (h.nonneg _), integral_const_mul, h.integral, abs_sub_comm t] using l⟩

end SteinbergRankThree.Constants.Small.Images
