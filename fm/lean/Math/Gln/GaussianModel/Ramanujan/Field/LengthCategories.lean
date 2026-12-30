import Gln.GaussianModel.Ramanujan.Field.ScalarExtension
import Gln.GaussianModel.Ramanujan.Field.Spaces.Functor
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits GaussianFoundations GaussianFoundations.Galois Filter
open GaussianFoundations.Laurent (OpField Op lin Products Lies)

variable {p : ℕ} {K : Type} [Field K] {F F' : Fld p} {C D : LenCat K} {R : Type} [OpField R] [Algebra K R] {c : ℝ}

def LenCat.Over (C : LenCat K) (F : Fld p) : Prop :=
  ∃ (R : Type) (_ : OpField R) (_ : Algebra K R), F.Embeds R ∧ Nonempty (LenFunctor K C (Space K R) 1)

theorem Fld.Embeds.over (h : F.Embeds R) : (Space K R).Over F := ⟨R, _, _, h, ⟨.id _ _⟩⟩

theorem Space.exists_spectator (K : Type) [Field K] [Algebra K R] {S : Set Site} (c : S.Countable) {q : R} (h : q * q = q) (o : Lies Sᶜ q) :
    ∃ (T : LenFunctor K (Space K R) (Space K R) ‖q‖) (i : T.obj (W K R) ⟶ W K R) (r : W K R ⟶ T.obj (W K R)), i ≫ r = 𝟙 _ ∧ r ≫ i = op K q ∧
      ∀ x : R, Lies S x → T.map (op K x) ≫ i = i ≫ op K x := by
  obtain ⟨U, l, d, o⟩ := o.exists_countable
  have := c.to_subtype; have := d.to_subtype
  obtain ⟨g, e⟩ := Site.exists_perm (u := Sum.elim (fun s : S => TestsBoundedBy.even s) fun s : U => TestsBoundedBy.odd s) (v := Sum.elim (↑) (↑)) (by
    rintro (⟨a, m⟩ | ⟨a, m⟩) (⟨b, n⟩ | ⟨b, n⟩) <;> simp <;> grind)
  obtain ⟨Z, i, r, ψ, ir, ri, k⟩ := exists_action_image ((op K).toRingHom.comp ((MulSemiringAction.toRingHom _ R g).comp (copyAlong TestsBoundedBy.even)))
    (q := op K q) (by rw [op_comp, h]) fun x => (op_comp ..).trans <| .trans (congrArg _ (((lies_copyAlong _ x).image g).apart o <| Set.disjoint_left.2 <| by
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ m; simpa using e (.inr ⟨_, m⟩)).commute) (op_comp ..).symm
  replace k (x : R) (o : Lies S x) : ψ x ≫ i = i ≫ op K x := (k x).trans <| congrArg (i ≫ op K ·) <| by
    simp [copyAlong_eq (g := g⁻¹) o fun s m => g.symm_apply_eq.2 (e (.inl ⟨s, m⟩)).symm]
  have := mono_of_mono_fac ir; have := epi_of_epi_fac ir
  obtain ⟨T, ι, t⟩ := exists_functor (K := K) (c := ‖q‖) ⟨ψ, fun a => (cancel_mono i).1 ((k _ (lies_algebraMap a)).trans (by
    rw [AlgEquiv.commutes]; exact show i ≫ (a • 𝟙 _) = (a • 𝟙 _) ≫ i by simp))⟩ ((rank_eq_len r i ri).symm.trans (rank_op q))
  exact ⟨T, ι.hom ≫ i, r ≫ ι.inv, by simp [reassoc_of% ir], by simpa, fun x o => by rw [reassoc_of% t, Category.assoc, ← k x o]; rfl⟩

theorem Space.exists_scale (l : 0 ≤ c) : Nonempty (LenFunctor K (Space K R) (Space K R) c) := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt c one_lt_two
  induction n generalizing c with
  | zero =>
    obtain ⟨q, i, rfl⟩ := Laurent.exists_idempotent R l (by simpa using h.le)
    exact (exists_spectator K Set.countable_empty i (by simp [OpField.lies])).nonempty
  | succ n k =>
    obtain ⟨T⟩ := @k (c / 2) (by positivity) (by rw [pow_succ] at h; linarith)
    let G : Space K R ⥤ Space K R := { obj X := X ⊞ X, map f := biprod.map f f }
    have : G.Additive := ⟨by intros; apply biprod.hom_ext <;> simp [G]⟩
    have : G.Linear K := ⟨by intros; apply biprod.hom_ext <;> simp [G]⟩
    exact ⟨T.comp (.ofRank G fun f => (rank_biprod_map f f).trans (two_mul _).symm) (by simp)⟩

theorem Space.exists_natural {D A : Type*} [Category D] [Preadditive D] [Ring A] (J : Space K R ⥤ D) [J.Additive] (φ : A →+* End (J.obj (W K R)))
    (c : ∀ a (x : W K R ⟶ W K R), J.map x ≫ φ a = φ a ≫ J.map x) :
    ∃ ρ : A →+* End J, ∀ a {X} (v : W K R ⟶ X), J.map v ≫ NatTrans.app (ρ a) X = φ a ≫ J.map v := by
  have ext {X Y} {f g : J.obj X ⟶ Y} (h : ∀ v : W K R ⟶ X, J.map v ≫ f = J.map v ≫ g) : f = g := by
    obtain ⟨n, u, v, e⟩ := through X
    rw [← cancel_epi (J.map (𝟙 X)), ← e]; simp [Preadditive.sum_comp, h]
  have ex (a X) : ∃ t : J.obj X ⟶ J.obj X, ∀ v, J.map v ≫ t = φ a ≫ J.map v := by
    obtain ⟨n, u, v, e⟩ := through X
    refine ⟨∑ i, J.map (u i) ≫ φ a ≫ J.map (v i), fun w => ?_⟩
    conv_rhs => rw [← Category.comp_id w, ← e]
    simp only [Preadditive.comp_sum, ← J.map_comp_assoc, reassoc_of% c]; simp [Preadditive.comp_sum]
  choose t e using ex
  let ρ (a : A) : J ⟶ J := ⟨t a, fun X Y f => ext fun v => by rw [← J.map_comp_assoc, e, reassoc_of% e, J.map_comp]⟩
  have eq {a} (τ : J ⟶ J) (h : τ.app _ = φ a) : ρ a = τ := NatTrans.ext (funext fun X => ext fun v => by rw [τ.naturality, h]; exact e ..)
  have w (a) : (ρ a).app (W K R) = φ a := by simpa using e a _ (𝟙 _)
  exact ⟨.mk' ⟨⟨ρ, eq (𝟙 J) φ.map_one.symm⟩, fun a b => eq (ρ b ≫ ρ a) (by rw [NatTrans.comp_app, w, w, map_mul]; rfl)⟩
    fun a b => eq (ρ a + ρ b) (by rw [NatTrans.app_add, w, w, map_add]), fun a _ v => e a _ v⟩

theorem rank_natural (J : LenFunctor K C D c) (ρ : R →+* End J.toFunctor) (x : R) {X Y : C} (f : X ⟶ Y) :
    rank (J.map f ≫ NatTrans.app (ρ x) Y) = c * (‖x‖ * rank f) := by
  have : rank (NatTrans.app (ρ x) (image f)) = _ := rank_action ((appRingHom _ (image f)).comp ρ) x
  conv_lhs => rw [← image.fac f, J.map_comp_assoc, NatTrans.naturality, rank_epi_comp, rank_comp_mono, this, len_obj J.toFunctor, len_image]
  ring

variable (K R) in
theorem Space.exists_action : ∃ J : LenFunctor K (Space K R) (Space K R) 1, Nonempty (R →+* End J.toFunctor) := by
  obtain ⟨m, d⟩ := exists_copies R K Bool
  obtain ⟨J, ι, e⟩ := exists_functor ((op K).toAlgHom.comp (m true)) len_W
  exact ⟨J, (exists_natural J.toFunctor ((conjRingHom ι).comp ((op K).toAlgHom.comp (m false)).toRingHom) fun a => (op K).surjective.forall.2 fun x =>
    comp_conjRingHom (e x) ((d Bool.false_ne_true a x).commute.map (op K))).nonempty⟩

theorem Space.exists_ultra {ι : Type} (𝒰 : Ultrafilter ι) {Q : ι → Type} [∀ i, OpField (Q i)] [∀ i, Algebra K (Q i)] (ψ : (∀ i, Q i) →ₐ[K] R)
    (t : ∀ x, Tendsto (‖x ·‖) 𝒰 (nhds ‖ψ x‖)) : Nonempty (LenFunctor K (BddFamily 𝒰 fun i => Space K (Q i)) (Space K R) 1) := by
  have : IsSplit (BddFamily 𝒰 fun i => Space K (Q i)) := ⟨fun f => by
    choose g e using fun i => IsSplit.regular (f.hom i); exact ⟨BddFamily.homMk g, BddFamily.hom_ext e⟩⟩
  let V : BddFamily 𝒰 fun i => Space K (Q i) := ⟨fun _ => W .., isBdd_of_le fun _ => len_W.le⟩
  let π : End V →ₐ[K] ∀ i, Q i := .pi fun i => (op K).symm.toAlgHom.comp ⟨⟨⟨⟨(·.hom i), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  let φ := (op K).toAlgHom.comp (ψ.comp π)
  obtain ⟨T, _, -, -, r, s⟩ := exists_functor_of_rank K (c := 1) φ.toRingHom (fun x => by
    rw [one_mul]
    exact (rank_op _).trans (tendsto_nhds_unique (t (π x)) ((BddFamily.tendsto_rank x).congr fun i =>
      .trans (congrArg rank ((op K).apply_symm_apply (x.hom i)).symm) (rank_op _)))) fun X => by
    obtain ⟨c, l⟩ := X.2
    choose! u v e using fun i (l : len (X.obj i) ≤ c) => exists_frame (l.trans (Nat.le_ceil c))
    refine ⟨_, ⟨_, fun k => BddFamily.homMk (u · k), fun k => BddFamily.homMk (v · k), rfl⟩,
      BddFamily.rank_eq_zero_iff.2 (tendsto_const_nhds.congr' (l.mono fun i l => (rank_eq_zero_iff.2 (sub_eq_zero.2 ?_)).symm))⟩
    exact ((BddFamily.eval 𝒰 _ i).map_sum ..).trans (e i l)
  have : T.Linear K := linear_of_id fun a X => s _ _ fun v u => by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]; exact map_smul φ a _
  exact ⟨.ofRank T r⟩

namespace LenCat.Over

theorem exists_lin (h : C.Over F) : ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (_ : Maass.IsRich L) (_ : Products L) (_ : Algebra K (Op L)),
    Nonempty (SitedFieldEmbedding F.L L) ∧ Nonempty (LenFunctor K C (Space K (Op L)) 1) := by
  obtain ⟨R, _, _, j, ⟨T⟩⟩ := h
  let _ := algebraOfFixed ((Laurent.toOp R).toRingHom.comp (algebraMap K R)) fun g a => by simp [← map_smul]
  exact ⟨lin R, _, _, ⟨Products.out.rich⟩, _, ‹_›, j, (Space.nonempty_functor ⟨(Laurent.toOp R).toRingHom, fun _ => rfl⟩).map T.trans⟩

theorem mono (h : C.Over F') (l : F ≤ F') : C.Over F := let ⟨R, _, _, j, T⟩ := h; ⟨R, _, _, j.mono l, T⟩

theorem exists_scale (h : C.Over F) (l : 0 ≤ c) : ∃ D : LenCat K, D.Over F ∧ Nonempty (LenFunctor K C D c) :=
  let ⟨_, _, _, j, ⟨T⟩⟩ := h; ⟨_, j.over, (Space.exists_scale l).map (T.comp · (one_mul c))⟩

theorem comap (h : D.Over F) (T : LenFunctor K C D c) (l : 0 < c := by positivity) : C.Over F :=
  let ⟨R, _, _, j, ⟨S⟩⟩ := h; ⟨R, _, _, j, (Space.exists_scale (inv_nonneg.2 l.le)).map ((T.trans S).comp · (mul_inv_cancel₀ l.ne'))⟩

theorem restrict {k : Type} [Field k] [Algebra k K] {C' : LenCat k} (h : C.Over F) (T : C' ⥤ C) [T.Additive]
    (r : ∀ {X Y} (f : X ⟶ Y), rank (T.map f) = rank f) (s : ∀ (a : k) X, T.map (a • 𝟙 X) = algebraMap k K a • 𝟙 _) : C'.Over F := by
  obtain ⟨R, _, _, j, ⟨S⟩⟩ := h
  let _ := algebraOfFixed ((algebraMap K R).comp (algebraMap k K)) (by simp)
  obtain ⟨G, _, -, -, a, b⟩ := Space.exists_additive K k (Space.op k (R := R)).toRingHom
  have : (T ⋙ S.toFunctor ⋙ G).Linear k := linear_of_id fun c X => by simpa [s] using b (algebraMap k K c) c ((Space.op k).commutes c) _
  exact ⟨R, _, ‹_›, j, ⟨.ofRank (T ⋙ S.toFunctor ⋙ G) fun f => by simp [a, rank_map S.toFunctor, r]⟩⟩

theorem ultra {ι : Type} (𝒰 : Ultrafilter ι) {C : ι → LenCat K} (h : ∀ i, (C i).Over F) : (LenCat.ultra 𝒰 C).Over F := by
  choose Q _ _ j T using h
  obtain ⟨R, _, _, ψ, j, t⟩ := Fld.exists_limit (K := K) 𝒰 j
  exact ⟨R, _, _, j, (Space.exists_ultra 𝒰 ψ t).map fun S => ((LenFunctor.family 𝒰 (fun i => (T i).some) tendsto_const_nhds).trans S).descend⟩

theorem exists_action (h : C.Over F) : ∃ (D : LenCat K) (J : LenFunctor K C D 1) (ρ : Op F.L →+* End J.toFunctor), D.Over F ∧
    ∀ (x : Op F.L) {X Y : C} (f : X ⟶ Y), rank (J.map f ≫ NatTrans.app (ρ x) Y) = ‖x‖ * rank f := by
  obtain ⟨R, _, _, j, ⟨T⟩⟩ := h
  obtain ⟨J, ⟨ρ⟩⟩ := Space.exists_action K R
  obtain ⟨i, n⟩ := j.exists_ringHom
  let σ : R →+* End (T.trans J).toFunctor := .comp ⟨⟨⟨fun τ : End J.toFunctor => T.toFunctor.whiskerLeft τ, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ ρ
  exact ⟨_, _, σ.comp i, j.over, fun x _ _ f => (rank_natural _ σ _ f).trans (by rw [n, one_mul])⟩

end LenCat.Over
end RamanujanBound
