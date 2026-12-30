import Gln.GaussianModel.FormsAsCovers.Sheaf.Fibre.UltraproductGenerators
import Gln.GaussianModel.FormsAsCovers.Sheaf.Fibre.UniversalFormulas
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.DenseFunctorLimits

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound Filter Topology Values
open Formula (lift liftIso)
open NullSerreQuotient (Q)

variable {P C : Type*} [Category P] [Preadditive P] [HasFiniteBiproducts P] [Category C] [Abelian C] [Length C] {L : Line P} {W : P ⥤ C} [W.Additive]
  (B : Band L W) (O : Pole L W) {θ ε : ℝ}

theorem rank_add_exc_le_len_of_fac {C : Type*} [Category C] [Abelian C] [SemiLength C] {U X Y Z : C} {u : U ⟶ Z} {j : Y ⟶ Z} {k : X ⟶ U} {c : X ⟶ Y} (e : k ≫ u = c ≫ j) :
    rank c + exc u j ≤ len Y := rank_add_rank_le (by rw [← reassoc_of% e, cokernel.condition, comp_zero])

theorem Band.exists_frame (thick : L.Thick W) {A : Formula P} {Y Z : C} (j : Y ⟶ (lift B.T).obj A) (_ : Mono j) (k : Z ⟶ _)
    (l : ∀ f, exc k (j ≫ B.times f A) ≤ θ) (pos : 0 < ε) : ∃ F : Frame O (B.times · A), len ((lift W).obj F.A) ≤ rank F.u + ε ∧ exc k F.u ≤ θ + 2 * ε ∧
      exc F.u j ≤ θ + 2 * ε ∧ exc F.u (j ≫ B.times L.y A) ≤ θ + 2 * ε ∧ len Y + len ((lift O.O).obj F.A) ≤ len ((lift W).obj F.A) + (θ + 2 * ε) := by
  obtain ⟨N, c, v, big, small, w, A', m, q, _, -, hv⟩ := B.exists_generators thick j _ l pos
  obtain ⟨v', w'⟩ : ∃ v', ∀ f, W.map (L.sec _ f) ≫ v' = v ≫ B.times f A := by
    have e (f) : W.map (L.sec _ f) ≫ B.π.app _ ≫ inv (B.T.map (L.sec _ L.x)) ≫ inv (B.T.map (L.sec N L.x)) ≫ B.val q = (v ≫ B.times f A) ≫ (lift B.T).map m := by
      have : inv (B.T.map (L.sec N L.x)) ≫ (B.ratio f).app N = (B.ratio f).app _ ≫ inv (B.T.map (L.sec N L.x)) := by
        rw [IsIso.inv_comp_eq, NatTrans.naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [Category.assoc v, ← NatTrans.naturality (liftNat _), ← Category.assoc v, hv, Category.assoc, Category.assoc, B.val_times, reassoc_of% this, B.π.naturality_assoc]
      exact congrArg _ (Category.assoc ..).symm
    refine ⟨Abelian.monoLift ((lift B.T).map m) (B.π.app _ ≫ inv (B.T.map (L.sec _ L.x)) ≫ inv (B.T.map (L.sec N L.x)) ≫ B.val q) ?_, fun f => ?_⟩
    · have z (f) := ((Category.assoc ..).symm.trans (e f =≫ cokernel.π ((lift B.T).map m))).trans (show _ = 0 by rw [Category.assoc, cokernel.condition, comp_zero])
      obtain ⟨t, h⟩ := O.desc _ (z L.x)
      exact h.symm.trans (by rw [zero_of_epi_comp ((L.nat W L.y ≫ O.p).app (L.τ.obj N)) (g := t) ((Category.assoc ..).trans ((_ ≫= h).trans (z L.y)))]; exact comp_zero)
    · rw [← cancel_mono ((lift B.T).map m), ← e, Category.assoc, Abelian.monoLift_comp]
  let i : (lift W).obj ((Formula.of P).obj (L.τ.obj N)) ≅ W.obj (L.τ.obj N) := (liftIso W).app _
  obtain ⟨F, t, _, e, near⟩ := Frame.exists_quot (O := O) (b := (B.times · A)) ⟨_, O.clean_of N, i.hom ≫ v, (liftIso (L.τ ⋙ W)).hom.app _ ≫ v', fun f => by
    rw [Category.assoc, ← w', liftNat_of]; simp [i]⟩ thick pos
  dsimp only at t e
  have fac (f) : (W.map (L.sec N f) ≫ i.inv ≫ (lift W).map t) ≫ F.u = c ≫ j ≫ B.times f A := by
    rw [Category.assoc, Category.assoc, e, i.inv_hom_id_assoc, w]
  have one := fac L.x
  rw [Band.times, show B.ratio L.x = 𝟙 _ by ext; simp [Band.ratio], liftNat_id, NatTrans.id_app, Category.comp_id] at one
  refine ⟨F, near, ?_, by linarith [rank_add_exc_le_len_of_fac one], by linarith [rank_add_exc_le_len_of_fac (fac L.y)], ?_⟩
  · rw [exc, ← rank_epi_comp ((lift W).map t), reassoc_of% e, rank_epi_comp]; linarith
  have := F.clean.epi
  have r := rank_add_rank_le (f := W.map (L.sec N L.x) ≫ i.inv ≫ (lift W).map t) (g := O.ρ F.A) (by
    rw [Category.assoc, Category.assoc, NatTrans.naturality, liftNat_of]
    rw [show (liftIso W).hom.app (L.τ.obj N) = i.hom from rfl]; simp only [Category.assoc]
    exact (_ ≫= i.inv_hom_id_assoc _).trans ((Category.assoc ..).symm.trans ((O.x_ρ N =≫ _).trans zero_comp)))
  have s := rank_comp_le_left (W.map (L.sec N L.x) ≫ i.inv ≫ (lift W).map t) F.u
  rw [one, rank_comp_mono] at s
  linarith [rank_of_epi (O.ρ F.A)]

section
variable {B} {I : Type*} {𝒰 : Ultrafilter I} {X X' : BddFamily 𝒰 fun _ => Formulas B.T}

abbrev Atlas.termsHom (t : X ⟶ X') : B.terms X ⟶ B.terms X' := BddFamily.homMk fun i => (lift B.T).map (t.hom i)

theorem Atlas.eval_map (t : X ⟶ X') : (Q _).map (termsHom t) = (B.eval 𝒰).map ((Q _).map t) := rfl

end

abbrev Frame.gen {O : Pole L W} {G : C} {b : L.S → (G ⟶ G)} (F : Frame O b) : Gen (lift O.O) G := ⟨_, F.A, F.u, O.ρ F.A⟩

open GenericFibreTheory.Rational in
theorem Gens.scaled {K K' S : Type*} [Category K] [Category K'] {J : K ⥤ C} {E : K' ⥤ C} {act : S → (E ⟶ E)} {y} {is : ∀ A, Gen J (E.obj A) → Prop}
    (h : Gens act y is 0) (w : NNReal) : Gens (J := ofScaled K w ⋙ J ⋙ toScaled C w) (E := ofScaled K' w ⋙ E ⋙ toScaled C w)
      (fun f => Functor.whiskerLeft _ (Functor.whiskerRight (act f) _)) y (fun A a => is A ⟨a.U, a.A, a.u, a.ρ⟩) 0 := by
  have x {X Y Z : Scaled w C} (j : X ⟶ Z) (f : Y ⟶ Z) : exc j f = w * exc ((ofScaled C w).map j) ((ofScaled C w).map f) := by rw [exc, rank_scaled, rank_map_π]
  have mul {a b : ℝ} (l : a ≤ b) := mul_le_mul_of_nonneg_left l w.coe_nonneg
  have mono {X Y : Scaled w C} (f : X ⟶ Y) (l : len ((ofScaled C w).obj X) ≤ rank ((ofScaled C w).map f) + 0) : len X ≤ rank f + 0 :=
    (mul l).trans (by rw [rank_scaled]; simp)
  refine ⟨fun m => h.epi m, fun g m => h.desc ((ofScaled C w).map g) m, fun f f' a b m n => ?_, fun {A Y Z θ} j k m l => ?_⟩
  · obtain ⟨c, k, l, p, q, le⟩ := h.sum ((ofScaled K' w).map f) ((ofScaled K' w).map f') m n
    refine ⟨⟨(toScaled C w).obj c.U, c.A, c.u, c.ρ⟩, k, mono _ l, p, q, fun g => ?_⟩
    rw [rank_scaled, rank_scaled, rank_scaled, ← mul_add]; exact mul (le ((ofScaled C w).map g))
  have : Nonempty S := ⟨y⟩
  let r (f) := exc ((ofScaled C w).map k) ((ofScaled C w).map j ≫ (act f).app ((ofScaled K' w).obj A))
  obtain ⟨c, n, p, q, s⟩ := h.ex (A := (ofScaled K' w).obj A) ((ofScaled C w).map j) ((ofScaled C w).map k) m
    (le_ciSup (f := r) ⟨_, Set.forall_mem_range.2 fun _ => rank_le_src _⟩)
  have le := (Real.mul_iSup_of_nonneg w.coe_nonneg r).trans_le (ciSup_le fun f => le_of_eq_of_le (x k _).symm (l f))
  have near {a : ℝ} (l : a ≤ iSup r + 0) : w * a ≤ θ + 0 := by linarith [mul l]
  have big {a b c d : ℝ} (l : 2 * a + b ≤ 2 * c - d + 3 * iSup r + 0) : 2 * (w * a) + w * b ≤ 2 * (w * c) - w * d + 3 * θ + 0 := by linarith [mul l]
  exact ⟨⟨(toScaled C w).obj c.U, c.A, c.u, c.ρ⟩, n, mono _ p, (x ..).trans_le (near q), by rw [x]; exact big s⟩

variable (thick : L.Thick W)
include thick

theorem gens (pos : 0 < ε) : Gens (fun f => liftNat (B.ratio f)) L.y (fun A a => ∃ F : Frame O (B.times · A), F.gen = a) ε where
  epi := by rintro _ _ ⟨F, rfl⟩; exact F.clean.epi
  desc := by
    rintro _ _ _ g ⟨F, rfl⟩ z
    obtain ⟨φ, e⟩ := F.clean.desc (F.v ≫ g) (by
      rwa [reassoc_of% F.comm, Band.times, show B.ratio L.x = 𝟙 _ by ext; simp [Band.ratio], liftNat_id, NatTrans.id_app, Category.id_comp])
    exact ⟨φ, by dsimp only [Pole.ρ]; rw [liftNat_comp, NatTrans.comp_app, Category.assoc, e, reassoc_of% F.comm]⟩
  sum := by
    rintro A A' D s t _ _ ⟨S, rfl⟩ ⟨T, rfl⟩
    have k {G : C} {b : L.S → (G ⟶ G)} (F F' : Frame O b) : ∃ (H : Frame O b) (p : F.A ⟶ H.A) (q : F'.A ⟶ H.A), len ((lift W).obj H.A) ≤ rank H.u + ε ∧
        (lift W).map p ≫ H.u = F.u ∧ (lift W).map q ≫ H.u = F'.u ∧ ∀ {V} (g : _ ⟶ V), rank (H.u ≫ g) ≤ rank (F.u ≫ g) + rank (F'.u ≫ g) := by
      obtain ⟨H, q, _, e, l⟩ := (F.sum F').exists_quot thick pos
      refine ⟨H, biprod.inl ≫ q, biprod.inr ≫ q, l, ?_, ?_, fun g => ?_⟩
      iterate 2 rw [Functor.map_comp_assoc, e]; simp [← Functor.map_comp_assoc, -Functor.map_comp]
      rw [← rank_epi_comp ((lift W).map q), reassoc_of% e, Preadditive.add_comp, Category.assoc, Category.assoc]
      exact (rank_add_le ..).trans (add_le_add (rank_comp_le_right ..) (rank_comp_le_right ..))
    obtain ⟨H, p, q, l, a, b, c⟩ := k (S.push (b' := (B.times · D)) ((lift B.T).map s) fun f => (liftNat (B.ratio f)).naturality _)
      (T.push ((lift B.T).map t) fun f => (liftNat (B.ratio f)).naturality _)
    exact ⟨H.gen, ⟨H, rfl⟩, l, ⟨_, p, a, (liftNat _).naturality p⟩, ⟨_, q, b, (liftNat _).naturality q⟩, c⟩
  ex {A Y Z θ} j k m l := by
    obtain ⟨F, near, a, b, c, d⟩ := B.exists_frame O thick j m k l (ε := ε / 6) (by positivity)
    refine ⟨F.gen, ⟨F, rfl⟩, by dsimp only; linarith, by dsimp only; linarith, ?_⟩
    have r := rank_le_exc_add_rank F.u (biprod.desc j (j ≫ B.times L.y A))
    have s : exc F.u (biprod.desc j (j ≫ B.times L.y A)) ≤ exc F.u j + exc F.u (j ≫ B.times L.y A) := by
      rw [exc, biprod.desc_eq, Preadditive.add_comp, Category.assoc, Category.assoc]
      exact (rank_add_le ..).trans (add_le_add (rank_comp_le_right ..) (rank_comp_le_right ..))
    rw [rank_desc, rank_of_mono j] at r
    dsimp only [Gen.size]
    linarith [rank_le_src F.u]

theorem hasGens {I : Type*} (𝒰 : Ultrafilter I) [Errors 𝒰] : HasGens (eval 𝒰 O.O O.O) (B.act 𝒰) fun _ => L.y := by
  obtain ⟨ε, pos, small⟩ := Errors.out (𝒰 := 𝒰)
  exact hasGens_ultra (J := fun _ => Formulas.eval O.O O.O) (E := fun _ => Formulas.eval B.T B.T) (act := fun _ f => liftNat (B.ratio f))
    (fun i => gens B O thick (pos i)) small pos small fun f X => evalNat_app ..

omit thick in
open GenericFibreTheory.Rational in
theorem HasGens.limit {K K' S I : Type*} [Category K] [Abelian K] [SemiLength K] [Category K'] [Abelian K'] [SemiLength K'] {J : K ⥤ C} {E : K' ⥤ C} [J.Additive]
    [PreservesFiniteLimits J] [PreservesFiniteColimits J] [Scales J 1] [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] [Scales E 1]
    {act : S → (E ⟶ E)} {y} (h : HasGens J act y) {𝒲 : Ultrafilter I} [Errors 𝒲] {w : I → NNReal} {act' : (I → S) → (Limit.map E 𝒲 w ⟶ Limit.map E 𝒲 w)}
    (comm : ∀ f X, (act' f).app ((Q _).obj X) = (Q _).map (X := (GenericFibreTheory.Rational.terms E 𝒲 w).obj X) (Y := (GenericFibreTheory.Rational.terms E 𝒲 w).obj X)
      (BddFamily.homMk fun i => (toScaled C (w i)).map ((act (f i)).app _))) : HasGens (Limit.map J 𝒲 w) act' fun _ => y := by
  obtain ⟨is, h, -⟩ := h
  obtain ⟨ε, pos, small⟩ := Errors.out (𝒰 := 𝒲)
  have _j (i : I) : Scales (ofScaled K (w i) ⋙ J ⋙ toScaled C (w i)) 1 := ⟨fun _ => (congrArg ((w i : ℝ) * ·) ((len_obj J _).trans (one_mul _))).trans (one_mul _).symm⟩
  have _e (i : I) : Scales (ofScaled K' (w i) ⋙ E ⋙ toScaled C (w i)) 1 := ⟨fun _ => (congrArg ((w i : ℝ) * ·) ((len_obj E _).trans (one_mul _))).trans (one_mul _).symm⟩
  exact hasGens_ultra (fun i => h.scaled (w i)) tendsto_const_nhds pos small comm

end FormsAsCovers.Sheaf.Fibre
