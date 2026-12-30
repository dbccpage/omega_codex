import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.AbelianModel.Subquotients
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.ExactClasses
import Gln.GaussianModel.Ramanujan.Field.Brackets.LinearAlgebraOfObject
import Mathlib.CategoryTheory.Center.Linear

noncomputable section

namespace SteinbergForms.Lifting.Amalgam
open CategoryTheory Limits RamanujanBound GaussianFoundations SteinbergRankThree.Picard.Slices.Subquot
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree.Bundles.DeFinettiTheory (toMap)

variable {N : Lin} [Ranked N] {E F : Obj N}

theorem rk_ker_add_range (f : E ⟶ F) : rk (ker f) + rk (range f) = rk E.top + rk F.bot := by
  have a := rk_exact .fst f.graph
  have b := rk_exact .snd f.graph
  have e : f.graph.map .fst = E.top := Lin.Sub.ext fun _ => Lin.Sub.mem_map_fst.trans ⟨fun ⟨_, h⟩ => (f.mem h).1, f.total⟩
  have s (x : E.shape.I ⊕ F.shape.I → N.M) : ∃ u v, x = Sum.elim u v := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
  have u : f.graph ⊓ .ker .fst = F.bot.map .inr := Lin.Sub.ext fun x => by
    obtain ⟨u, v, rfl⟩ := s x
    have := f.null (y := v) (zero_mem _)
    simp [Sum.elim_eq_iff, Lin.Sub.Rel] at this ⊢; grind
  have v : f.graph ⊓ .ker .snd = (ker f).map .inl := Lin.Sub.ext fun x => by
    obtain ⟨u, v, rfl⟩ := s x
    simp [Sum.elim_eq_iff, mem_ker, Lin.Sub.Rel]; grind
  rw [e, u, rk_map_eq (by simp [funext_iff])] at a
  rw [v, rk_map_eq (f := .inl) (by simp [funext_iff])] at b
  rw [range]; linarith

instance instLengthObj_gaussianModel : Length (Obj N) where
  len E := rk E.top - rk E.bot
  len_nonneg E := sub_nonneg.2 (rk_mono E.le)
  len_add S s := by
    have a := rk_ker_add_range S.f
    have b := rk_ker_add_range S.g
    obtain ⟨_, k, -, e⟩ := exists_sub_of_le (le_ker S.g) (ker_le _)
    obtain ⟨_, q, -, d⟩ := exists_quot_of_le (le_range S.f) (range_le _)
    have := comp_eq_zero.1 (s.exact.comp_eq_zero (comp_eq_zero.2 e.le) (comp_eq_zero.2 d.ge))
    rw [(mono_iff.1 s.mono_f).antisymm (le_ker _), (comp_eq_zero.1 S.zero).antisymm (by rwa [e, d] at this)] at a
    rw [← (epi_iff.1 s.epi_g).antisymm (range_le _)] at b
    linarith
  isZero_of_len {E} h := (IsZero.iff_id_eq_zero _).2 (eq_zero_iff.2 ((range_le _).trans (eq_of_le_of_rk_le E.le (sub_eq_zero.1 h).le).ge))

theorem len_eq (E : Obj N) : len E = rk E.top - rk E.bot := rfl

theorem rank_eq (f : E ⟶ F) : rank f = rk (range f) - rk F.bot := by
  obtain ⟨X, k, i, e⟩ := exists_sub_of_le (le_range f) (range_le _)
  obtain ⟨u, h⟩ := exists_lift i e.ge
  have := mono_iff.2 i
  have : Epi u := epi_iff.2 fun x m => by
    obtain ⟨y, a⟩ := k.total m
    obtain ⟨z, b⟩ := mem_range.1 (e ▸ mem_range.2 ⟨x, a⟩)
    obtain ⟨w, c, d⟩ := Lin.Sub.rel_relComp.1 (show (u ≫ k).graph.Rel z y from h ▸ b)
    exact mem_range.2 ⟨z, (u.congr c).2 (i (mem_ker.2 (by simpa using d.sub a)))⟩
  have := rk_ker_add_range k
  rw [e, i.antisymm (le_ker _)] at this
  rw [rank_eq_len u k h, len_eq]; linarith

theorem nonempty_linear (q : ℚ →+* Op N) : Nonempty (Linear ℚ (Obj N)) := by
  let _ : CommRing (CatCenter (Obj N)) := { mul_comm := fun a b => by ext X; exact a.naturality (b.app X) |>.trans rfl }
  refine ⟨.ofRingMorphism (IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom (CatCenter (Obj N))) fun n => ?_)⟩
  have i := (Op.isUnit_iff_bijective.1 ((Int.cast_ne_zero (α := ℚ).2 (nonZeroDivisors.coe_ne_zero n)).isUnit.map q)).1
  have e (x : N.M) : q (n : ℤ) x = n.1 • x := by rw [map_intCast]; rfl
  refine (isUnit_iff_isIso _).2 ((NatTrans.isIso_iff_isIso_app _).2 fun E => ?_)
  let f : Mat E.shape.I E.shape.I := .of fun x k => n.1 • x k
  have s : E.top.map f = E.top := eq_of_le_of_rk_le (Lin.Sub.map_le_iff.2 fun x m => by simpa [f] using! zsmul_mem m n.1)
    (rk_map_eq fun x _ z => funext fun k => i (by simpa only [f, e, Mat.of_app, Pi.zero_apply, smul_zero] using congrFun z k)).ge
  have r (n : ℤ) {x} (m : x ∈ E.top) : (n • 𝟙 E).graph.Rel x (n • x) := by
    induction n with
    | zero => simpa using zero_rel m
    | succ n h => simpa only [add_smul, one_smul] using add_rel h (g := 𝟙 E) (Arrow.id_rel m)
    | pred n h => simpa only [sub_eq_add_neg, add_smul, neg_one_smul] using add_rel h (neg_rel (f := 𝟙 E) (Arrow.id_rel m))
  have : Epi (n.1 • 𝟙 E) := epi_iff.2 fun y m => let ⟨x, m, e⟩ := s.ge m; mem_range.2 ⟨x, by convert r n m; rw [← e]; simp [f]; rfl⟩
  rw [eq_intCast, ← zsmul_one]
  exact NatTrans.app_zsmul E (𝟙 (𝟭 (Obj N))) n.1 ▸ isIso_of_epi_of_len_le (n.1 • 𝟙 E) le_rfl

theorem exists_object (q : ℚ →+* Op N) : ∃ (D : LenCat ℚ) (Y : D) (φ : Op N →+* End Y), ∀ x, rank (φ x) = ‖x‖ := by
  obtain ⟨_⟩ := nonempty_linear q
  let W : Obj N := ⟨.unit, ⊥, ⊤, bot_le⟩
  have m (x : Op N) : Maps W W (toMap x) := ⟨fun _ _ => trivial, fun y (h : y = 0) => show _ = 0 by rw [h, map_zero]⟩
  have r (x : Op N) (y) := (m x).rel (x := y) trivial
  refine ⟨.of (Obj N), W, .mk' ⟨⟨fun x => ofMap W W (toMap x), Arrow.ext fun y h => ⟨_, r 1 y, Arrow.id_rel h⟩⟩,
    fun a b => Arrow.ext fun y _ => ⟨_, r _ y, comp_rel (r b y) (r a _)⟩⟩ fun a b => Arrow.ext fun y _ => ⟨_, r _ y, add_rel (r a y) (r b y)⟩,
    fun x => (rank_eq (ofMap W W (toMap x))).trans ?_⟩
  rw [(m x).range_eq]
  change rk ((toMap x).image ⊤ ⊔ ⊥) - rk (⊥ : N.Sub Unit) = rk x.range
  rw [sup_bot_eq, rk_bot, sub_zero]; congr 1; ext; simp [Laurent.unit_fun_eq, Laurent.exists_unit_fun]

theorem exists_lin {D : LenCat ℚ} {Y : D} (p : 0 < len Y) : ∃ (N : Lin) (_ : Ranked N) (φ : End Y →+* Op N), ∀ x, ‖φ x‖ = rank x / len Y := by
  obtain ⟨N, _, φ, h⟩ := exists_lin_of_object p
  refine ⟨N, ‹_›, φ, fun x => .trans (by simp) ((h fun _ : Fin 1 => x).trans ?_)⟩
  congr 1
  exact rank_congr (biproductUniqueIso _) (.refl _) (by ext i; obtain rfl := Subsingleton.elim default i; simp [limitBiconeOfUnique])

end SteinbergForms.Lifting.Amalgam
