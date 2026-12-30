import Gln.GaussianModel.FormsAsCovers.Sheaf.Fibre.ScalarSpan
import Gln.GaussianModel.FormsAsCovers.Sheaf.RationalSheaves

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound Filter Topology Values
open Formula (lift)
open NullSerreQuotient (Q)

variable {P C : Type*} [Category P] [Preadditive P] [Category C] [Abelian C] {L : Line P} {W : P ⥤ C} {θ : ℝ}

variable (L W) in
structure Band where
  T : P ⥤ C
  [additive : T.Additive]
  π : W ⟶ T
  iso (V) : IsIso (T.map (L.sec V L.x))
  high (V : P) : ∃ (U : P) (h : V ⟶ U), Mono (T.map h) ∧ Epi (π.app U)

attribute [instance] Band.additive Band.iso

namespace Band

variable (B : Band L W)

def ratio (f : L.S) : B.T ⟶ B.T where
  app V := B.T.map (L.sec V f) ≫ inv (B.T.map (L.sec V L.x))
  naturality U V k := by
    rw [← cancel_mono (B.T.map (L.sec V L.x))]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← B.T.map_comp, L.natural]; simp

variable [HasFiniteBiproducts P] [Length C] [W.Additive] (thick : L.Thick W)

abbrev times (f : L.S) (A : Formula P) := (liftNat (B.ratio f)).app A

abbrev val {N : P} {A : Formula P} (q : (Formula.of P).obj N ⟶ A) : B.T.obj N ⟶ (lift B.T).obj A := (Formula.liftIso B.T).inv.app N ≫ (lift B.T).map q

omit [Length C] [W.Additive] in
set_option backward.isDefEq.respectTransparency false in
theorem val_times {N : P} {A : Formula P} (q : (Formula.of P).obj N ⟶ A) (f) : B.val q ≫ B.times f A = (B.ratio f).app N ≫ B.val q := by
  rw [Category.assoc, NatTrans.naturality, liftNat_of]; simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

omit [Length C] [W.Additive] in
set_option backward.isDefEq.respectTransparency false in
theorem val_comp {N N' : P} {A : Formula P} (k : N' ⟶ N) (q : (Formula.of P).obj N ⟶ A) : B.val ((Formula.of P).map k ≫ q) = B.T.map k ≫ B.val q := by
  rw [val, Functor.map_comp]; exact ((Formula.liftIso B.T).inv.naturality_assoc k _).symm

section
include thick
variable {A : Formula P} {Y : C} (j : Y ⟶ (lift B.T).obj A) [Mono j] {ε : ℝ}

theorem exists_generators {Z : C} (g : _ ⟶ Z) (l : ∀ f, rank ((j ≫ B.times f A) ≫ g) ≤ θ) (pos : 0 < ε) :
    ∃ (N : P) (c : W.obj N ⟶ Y) (v : W.obj (L.τ.obj N) ⟶ _), len Y ≤ rank c + θ + 2 * ε ∧ rank (v ≫ g) ≤ θ + ε ∧
      (∀ f, W.map (L.sec N f) ≫ v = c ≫ j ≫ B.times f A) ∧ ∃ (A' : Formula P) (m : A ⟶ A') (q : (Formula.of P).obj N ⟶ A'), Mono ((lift B.T).map m) ∧
        c ≫ j ≫ (lift B.T).map m = B.π.app N ≫ B.val q ∧ v ≫ (lift B.T).map m = B.π.app _ ≫ inv (B.T.map (L.sec N L.x)) ≫ B.val q := by
  obtain ⟨A', m, V, q, _, _⟩ : ∃ (A' : Formula P) (m : A ⟶ A') (V : P) (q : (Formula.of P).obj V ⟶ A'), Mono ((lift B.T).map m) ∧ Epi (B.π.app V ≫ B.val q) := by
    obtain ⟨K, U, p, i, -, _, _⟩ := Formula.exists_subquotient A
    obtain ⟨V, h, mono, _⟩ := B.high U
    have : Mono ((lift B.T).map ((Formula.of P).map h)) := by rwa [mono_iff_rank, rank_lift_of, len_lift_of, ← mono_iff_rank]
    have : Mono ((lift B.T).map (i ≫ (Formula.of P).map h)) := by rw [Functor.map_comp]; infer_instance
    refine ⟨_, pushout.inl p (i ≫ (Formula.of P).map h), V, pushout.inr .., ?_, @epi_comp _ _ _ _ _ _ _ _ (epi_comp ((Formula.liftIso B.T).inv.app V) _)⟩
    rw [← PreservesPushout.inl_iso_hom]; infer_instance
  obtain ⟨s, N, k, span, z, near⟩ := thick.dense ((B.π.app V ≫ B.val q) ≫ cokernel.π (j ≫ (lift B.T).map m)) pos
  rw [rank_epi_comp, rank_π, rank_of_mono (j ≫ _)] at near
  obtain ⟨c, hc⟩ : ∃ c, c ≫ j ≫ (lift B.T).map m = W.map k ≫ B.π.app V ≫ B.val q :=
    ⟨_, Abelian.monoLift_comp (j ≫ (lift B.T).map m) _ ((Category.assoc ..).trans z)⟩
  have big := rank_sylvester (W.map k) (B.π.app V ≫ B.val q)
  rw [← hc, rank_comp_mono c, rank_of_epi (B.π.app V ≫ _)] at big
  rw [B.π.naturality_assoc, ← val_comp] at hc
  generalize (Formula.of P).map k ≫ q = q' at hc
  have w (f) : W.map (L.sec N f) ≫ B.π.app _ ≫ inv (B.T.map (L.sec N L.x)) ≫ B.val q' = (c ≫ j ≫ B.times f A) ≫ (lift B.T).map m := by
    rw [Category.assoc, Category.assoc, ← NatTrans.naturality, ← Category.assoc j, ← Category.assoc c, hc, Category.assoc, val_times, B.π.naturality_assoc]
    exact congrArg _ (Category.assoc ..).symm
  obtain ⟨v, hv⟩ : ∃ v, v ≫ (lift B.T).map m = B.π.app _ ≫ inv (B.T.map (L.sec N L.x)) ≫ B.val q' :=
    ⟨_, Abelian.monoLift_comp _ _ (span _ fun f _ => by rw [← Category.assoc, w, Category.assoc, cokernel.condition, comp_zero])⟩
  replace w (f) : W.map (L.sec N f) ≫ v = c ≫ j ≫ B.times f A := by rw [← cancel_mono ((lift B.T).map m), ← w, Category.assoc, hv]
  obtain ⟨N', t, a, b⟩ := thick.tight (v ≫ g) (θ := θ) (fun f => by rw [← Category.assoc, w, Category.assoc]; exact (rank_comp_le_right ..).trans (l f)) pos
  refine ⟨N', W.map t ≫ c, W.map (L.τ.map t) ≫ v, by linarith [rank_sylvester (W.map t) c], by rwa [Category.assoc], fun f => ?_,
    A', m, (Formula.of P).map t ≫ q', ‹_›, by rw [Category.assoc, hc, val_comp, B.π.naturality_assoc], ?_⟩
  · rw [← W.map_comp_assoc, ← L.natural, W.map_comp_assoc, w, Category.assoc]
  · rw [Category.assoc, hv, val_comp, B.π.naturality_assoc]
    refine congrArg _ ((IsIso.eq_inv_comp _).2 ?_)
    rw [← B.T.map_comp_assoc, ← L.natural, B.T.map_comp_assoc, IsIso.hom_inv_id_assoc]

theorem exists_near_kernel (wide : ∀ V, Epi (B.π.app (L.τ.obj V))) (l : ∀ f, exc j (j ≫ B.times f A) ≤ θ) (pos : 0 < ε) :
    ∃ (A' : Formula P) (a : A ⟶ A'), Epi a ∧ rank (j ≫ (lift B.T).map a) ≤ θ + 2 * ε ∧ len ((lift B.T).obj A) ≤ rank ((lift B.T).map a) + len Y + (θ + ε) := by
  obtain ⟨N, c, v, big, small, -, A', m, q, _, hc, hv⟩ := B.exists_generators thick j _ l pos
  have r {X} (u : X ⟶ _) : rank (u ≫ (lift B.T).map (factorThruImage (m ≫ cokernel.π q))) = rank (u ≫ (lift B.T).map m ≫ (lift B.T).map (cokernel.π q)) := by
    rw [← rank_comp_mono _ ((lift B.T).map (image.ι _)), Category.assoc, ← Functor.map_comp, image.fac, Functor.map_comp]
  refine ⟨_, factorThruImage (m ≫ cokernel.π q), inferInstance, ?_, ?_⟩
  · have z : B.val q ≫ (lift B.T).map (cokernel.π q) = 0 := (Category.assoc ..).trans (by erw [← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero])
    have := rank_add_rank_le (f := c) (g := j ≫ (lift B.T).map m ≫ (lift B.T).map (cokernel.π q))
      (by rw [← Category.assoc j, ← Category.assoc, hc, Category.assoc, z, comp_zero])
    linarith [r j]
  · have a := r (𝟙 _)
    have b := congrArg rank hv
    rw [Category.id_comp, Category.id_comp, ← Functor.map_comp, rank_map_π] at a
    rw [rank_comp_mono, rank_epi_comp, rank_epi_comp] at b
    linarith [rank_le_exc_add_rank ((lift B.T).map q) ((lift B.T).map m), rank_of_mono ((lift B.T).map m), rank_le_exc_add_rank j v, rank_of_mono j, show exc j v ≤ _ from small,
      show rank (B.val q) = rank ((lift B.T).map q) from rank_epi_comp ((Formula.liftIso B.T).inv.app N) _]

end

variable {I : Type*} (𝒰 : Ultrafilter I)

abbrev eval := Values.eval 𝒰 B.T B.T

abbrev act (f : I → L.S) : B.eval 𝒰 ⟶ B.eval 𝒰 := evalNat 𝒰 B.T fun i => B.ratio (f i)

variable {𝒰}

abbrev terms (X : BddFamily 𝒰 fun _ => Formulas B.T) : BddFamily 𝒰 fun _ => C := ⟨_, isBdd_eval 𝒰 B.T B.T X⟩

variable (𝒰) in
class _root_.FormsAsCovers.Sheaf.Fibre.Errors : Prop where
  out : ∃ ε : I → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε 𝒰 (𝓝 0)

instance : Errors (hyperfilter ℕ) := ⟨_, fun _ => by positivity, (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop⟩

variable [Errors 𝒰]

set_option backward.isDefEq.respectTransparency false

omit [W.Additive] in
theorem exists_uniform {X} {Y Z : BddFamily 𝒰 fun _ => C} (j : Y ⟶ B.terms X) (k : Z ⟶ B.terms X)
    (l : ∀ f, exc ((Q _).map k) ((Q _).map j ≫ (B.act 𝒰 f).app ((Q _).obj X)) ≤ θ) :
    ∃ t : I → ℝ, Tendsto t 𝒰 (𝓝 θ) ∧ ∀ i f, exc (k.hom i) (j.hom i ≫ B.times f (X.obj i)) ≤ t i := by
  obtain ⟨ε, pos, small⟩ := Errors.out (𝒰 := 𝒰)
  choose f max using fun i => exists_near_max (fun f => exc (k.hom i) (j.hom i ≫ B.times f (X.obj i))) (fun _ => rank_le_src _) (pos i)
  have t := ((tendsto_excess₂ k (j ≫ termsNat 𝒰 B.T (fun i => B.ratio (f i)) X)).add small).max (tendsto_const_nhds (x := θ))
  rw [add_zero, Functor.map_comp, ← evalNat_app, max_eq_right (l f)] at t
  exact ⟨_, t, fun i g => le_max_of_le_left (max i g)⟩

include thick in
theorem exists_quotient (wide : ∀ V, Epi (B.π.app (L.τ.obj V))) {A : Values 𝒰 B.T} {N} (q : (B.eval 𝒰).obj A ⟶ N) [Epi q]
    (keeps : ∀ f, ∃ c, q ≫ c = (B.act 𝒰 f).app A ≫ q) : ∃ (A' : _) (a : A ⟶ A') (e : N ≅ (B.eval 𝒰).obj A'), Epi a ∧ q ≫ e.hom = (B.eval 𝒰).map a := by
  obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective A
  obtain ⟨ε, pos, small⟩ := Errors.out (𝒰 := 𝒰)
  obtain ⟨Y, j, _, e, w⟩ := NullSerreQuotient.exists_subobject (Y := B.terms X) (kernel.ι q)
  obtain ⟨t, lim, le⟩ := B.exists_uniform j j (θ := 0) fun f => by
    obtain ⟨c, h⟩ := keeps f
    have z : ((Q _).map j ≫ (B.act 𝒰 f).app ((Q _).obj X)) ≫ q = 0 := zero_of_epi_comp e.hom (by rw [Category.assoc, ← h, reassoc_of% w, kernel.condition_assoc, zero_comp])
    rw [← kernel.lift_ι q _ z]; nth_rw 1 [← w]; rw [← Category.assoc, exc_comp_self]
  choose A' a epi p r using fun i => @exists_near_kernel _ _ _ _ _ _ _ _ _ B _ _ _ thick (X.obj i) _ (j.hom i) ((BddFamily.eval 𝒰 _ i).map_mono j) _ wide (le i) (pos i)
  let X' : BddFamily 𝒰 fun _ => Formulas B.T := ⟨A', X.2.imp fun _ h => h.mono fun i => (@len_le_of_epi _ _ _ _ _ _ _ ((lift B.T).map_epi (a i))).trans⟩
  let u : X ⟶ X' := BddFamily.homMk a
  have : Epi u := ⟨fun _ _ e => BddFamily.hom_ext fun i => (epi i).left_cancellation _ _ congr(($e).hom i)⟩
  let v : B.terms X ⟶ B.terms X' := BddFamily.homMk fun i => (lift B.T).map (a i)
  have z : kernel.ι q ≫ (B.eval 𝒰).map ((Q _).map u) = 0 := by
    have : (Q _).map (j ≫ v) = 0 := Ultra.map_eq_zero_iff.2 (squeeze_zero (fun _ => rank_nonneg _) p (by simpa using lim.add (small.const_mul 2)))
    rw [← w, Category.assoc]; exact (e.hom ≫= ((Q _).map_comp j v).symm.trans this).trans comp_zero
  have l := le_of_tendsto_of_tendsto' (B.terms X).tendsto_len (((BddFamily.tendsto_rank v).add Y.tendsto_len).add (lim.add small)) r
  have fac := Abelian.comp_epiDesc q _ z
  have := epi_of_epi_fac fac
  have : IsIso (Abelian.epiDesc q _ z) := isIso_of_epi_of_len_le _ <| by
    have a : rank v = _ := (NullSerreQuotient.rank_map v).symm.trans (rank_of_epi ((B.eval 𝒰).map ((Q _).map u)))
    have b : len (B.terms X) = _ := isAdditive_len.of_epi q
    have c := (len_congr e).trans (NullSerreQuotient.len_obj Y)
    linarith
  exact ⟨_, (Q _).map u, asIso (Abelian.epiDesc q _ z), inferInstance, fac⟩

include thick in
theorem share (wide : ∀ V, Epi (B.π.app (L.τ.obj V))) {D : Type*} [Category D] [Abelian D] [SemiLength D] (Φ : _ ⥤ D) {Ψ : Values 𝒰 B.T ⥤ D} {μ : ℝ}
    [Ψ.PreservesEpimorphisms] [Scales Ψ μ] (z : Ψ ⟶ B.eval 𝒰 ⋙ Φ) (mono : ∀ A, Mono (z.app A)) {A N} (q : (B.eval 𝒰).obj A ⟶ N) [Epi q]
    (keeps : ∀ f, ∃ c, q ≫ c = (B.act 𝒰 f).app A ≫ q) : rank (z.app A ≫ Φ.map q) = μ * len N := by
  obtain ⟨A', a, e, _, h⟩ := B.exists_quotient thick wide q keeps
  rw [← rank_comp_mono _ (Φ.map e.hom), Category.assoc, ← Φ.map_comp, h, ← Functor.comp_map, ← z.naturality, rank_comp_mono, rank_of_epi, len_obj Ψ,
    len_congr e, len_obj (B.eval 𝒰), one_mul]

end Band

end FormsAsCovers.Sheaf.Fibre
