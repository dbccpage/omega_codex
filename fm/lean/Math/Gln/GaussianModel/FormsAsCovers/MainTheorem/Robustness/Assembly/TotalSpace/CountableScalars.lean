import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.Shtukas

noncomputable section
namespace FormsAsCovers.Summit.Far.Halves
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom Counted
open Grand.Variety hiding Term
open Grand.Limit (IsConvex majorant)
open scoped Pointwise Grand.Volume

theorem countable_sup {E : Type} [AddCommGroup E] [Module ℚ E] (V N : Submodule ℚ E) [Countable V] [Countable N] : Countable ↥(V ⊔ N) :=
  Function.Surjective.countable (f := fun p : V × N => (⟨_, Submodule.add_mem_sup p.1.2 p.2.2⟩ : ↥(V ⊔ N))) fun x =>
    let ⟨a, i, b, j, e⟩ := Submodule.mem_sup.1 x.2; ⟨(⟨a, i⟩, ⟨b, j⟩), Subtype.ext e⟩

theorem exists_hotel {E : Type} [AddCommGroup E] [Module ℚ E] (V N : Submodule ℚ E) [Countable V] (big : ¬Countable N) (l : E →ₗ[ℚ] E) (fix : ∀ x ∈ V ⊔ N, l x = x) :
    ∃ f p : E →ₗ[ℚ] E, (∀ x ∈ V, p x = 0) ∧ ∀ x, p (f x) = x ∧ x - f (p x) ∈ V ∧ f x - x ∈ N ∧ (l x = 0 → f x = x) := by
  obtain ⟨M, off, sum⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : V ⊓ N ≤ N)
  have le : M ≤ N := le_sup_right.trans sum.le
  have large : Cardinal.aleph0 ≤ Module.rank ℚ M := not_lt.1 fun lt => big <|
    have := Module.rank_lt_aleph0_iff.1 lt; have : Countable M := Finsupp.Countable.of_moduleFinite (R := ℚ); have := countable_sup V M
    (Submodule.inclusion_injective (sum.ge.trans (sup_le_sup_right inf_le_left M))).countable
  obtain ⟨j⟩ : Nonempty ((V × M) ≃ₗ[ℚ] M) :=
    nonempty_linearEquiv_of_rank_eq (rank_prod'.trans (Cardinal.add_eq_right large ((rank_le_card ..).trans (Cardinal.mk_le_aleph0.trans large))))
  obtain ⟨g, inv⟩ := (V.subtype.coprod M.subtype).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 <| by
    rintro ⟨a, b⟩ (e : a.1 + b.1 = 0)
    obtain rfl : b = 0 := Subtype.ext (off.le_bot ⟨⟨by rw [eq_neg_of_add_eq_zero_right e]; exact V.neg_mem a.2, le b.2⟩, b.2⟩)
    simpa using e
  have one (a : V) : g (l a) = (a, 0) := by simpa [fix _ (Submodule.mem_sup_left a.2)] using congr($inv (a, 0))
  have two (b : M) : g (l b) = (0, b) := by simpa [fix _ (Submodule.mem_sup_right (le b.2))] using congr($inv (0, b))
  obtain ⟨f, eq⟩ : ∃ f : E →ₗ[ℚ] E, ∀ x, f x = x + ↑(j (g (l x)) - (g (l x)).2) := ⟨.id + M.subtype ∘ₗ (j.toLinearMap - .snd ..) ∘ₗ g ∘ₗ l, fun _ => rfl⟩
  obtain ⟨p, eq'⟩ : ∃ p : E →ₗ[ℚ] E, ∀ x, p x = x + (↑(j.symm (g (l x)).2 - g (l x)).1 + ↑(j.symm (g (l x)).2 - g (l x)).2) :=
    ⟨.id + V.subtype.coprod M.subtype ∘ₗ (j.symm.toLinearMap ∘ₗ .snd .. - .id) ∘ₗ g ∘ₗ l, fun _ => rfl⟩
  have a (x) : g (l (f x)) = ((g (l x)).1, j (g (l x))) := by rw [eq, map_add, map_add, two]; ext <;> simp
  have b (x) : g (l (p x)) = j.symm (g (l x)).2 := by simp only [eq', map_add, one, two]; ext <;> simp
  refine ⟨f, p, fun x m => by simp [eq', one ⟨x, m⟩], fun x => ⟨?_, ?_, by rw [eq, add_sub_cancel_left]; exact le (Subtype.prop _), fun z => by simp [eq, z]⟩⟩
  · rw [eq', a, eq]; simp; abel
  convert (g (l x) - j.symm (g (l x)).2).1.2 using 1
  rw [eq, b, eq']; simp; abel

variable {P P' Q ι : Type} {d d' n : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets d' P'] [Limit.Divisors Q] {W : Counted P} {W' : Counted P'} {L : Lin} [World L] [Arith L]
  [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] {A A₀ : W.Atlas} {B : W'.Atlas}

structure IsTrivial (H : W.Fibres 𝓖 Unit) (τ : W.E) : Prop where
  base : τ ∈ range H.hom.exp
  mono : W.monos.Mono τ 1
  val (p) : W.val p τ = 0

structure ExponentAvoidance (H : W.Fibres 𝓖 Unit) (V : Submodule ℚ W.E) where
  (exp proj : W.E →+ W.E)
  left (ψ) : proj (exp ψ) = ψ
  zero : ∀ ψ ∈ V, proj ψ = 0
  rest (ψ) : ψ - exp (proj ψ) ∈ V
  trivial (ψ) : IsTrivial H (exp ψ - ψ)
  own (φ) : exp (Pi.single (H.index ()) φ) = Pi.single (H.index ()) φ
  le : (V : Set W.E) ⊆ range H.hom.exp
  base (ψ) : H.hom.exp ψ (H.index ()) = 0

variable {H : W.Fibres 𝓖 Unit} {H' : W'.Fibres 𝓖 ι} {i : ι} {f : W.Hom W'.toSource} {V : Submodule ℚ W.E}

theorem nonempty_hotel [Countable V] (le : (V : Set W.E) ⊆ range H.hom.exp) (base : ∀ ψ, H.hom.exp ψ (H.index ()) = 0) {o : ℝ →+ W.E} (inj : Function.Injective o)
    (h : ∀ t, IsTrivial H (o t)) : Nonempty (ExponentAvoidance H V) := by
  obtain ⟨l, eq⟩ : ∃ l : W.E →ₗ[ℚ] W.E, ∀ ψ, l ψ = ψ - Pi.single (H.index ()) (ψ (H.index ())) :=
    ⟨.id - .single ℚ (fun j => (W.𝓕 j).E) (H.index ()) ∘ₗ .proj (H.index ()), fun _ => rfl⟩
  have fix : ∀ ψ ∈ range H.hom.exp, l ψ = ψ := forall_mem_range.2 (by simp [eq, base])
  obtain ⟨f, p, zero, k⟩ := exists_hotel V o.toRatLinearMap.range (fun _ => not_countable (Function.Injective.countable (f := o.toRatLinearMap.rangeRestrict)
    fun _ _ e => inj congr($e.1))) l (show _ ≤ l.eqLocus .id from sup_le (fun _ m => fix _ (le m)) fun _ ⟨t, e⟩ => fix _ (e ▸ (h t).base))
  exact ⟨f.toAddMonoidHom, p.toAddMonoidHom, (k · |>.1), zero, (k · |>.2.1), fun ψ => (k ψ).2.2.1.elim fun t e => (congrArg (IsTrivial H) e).mp (h t),
    fun _ => (k _).2.2.2 (by simp [eq]), le, base⟩

namespace ExponentAvoidance
variable (h : ExponentAvoidance H V)

def hom : W.Hom W.toSource := { same W with
  exp := h.exp
  injective := Function.LeftInverse.injective h.left
  mono {ψ _} k := by simpa [same] using W.monos.mul ((same W).mono k) (h.trivial ψ).mono }

theorem val (p ψ) : W.val p (h.exp ψ) = W.val p ψ := sub_eq_zero.1 ((map_sub ..).symm.trans ((h.trivial ψ).val p))

theorem hom_emb (a) : h.hom.change.hom (emb (Op W.Ω) W.F a) = emb _ W.F a := (h.hom.change_emb a).trans (congrArg _ (Op.graph_inj.1 (by simp [hom, same])))

theorem exp_mem {ψ} : ψ ∈ range H.hom.exp → h.exp ψ ∈ range H.hom.exp
  | ⟨a, e⟩ => let ⟨b, k⟩ := (h.trivial ψ).base; ⟨a + b, by rw [map_add, e, k, add_sub_cancel]⟩

def beside : Beside H H () h.hom := ⟨SitedFieldEmbedding.ext fun _ _ _ => rfl, fun _ => id, h.proj, h.left, fun ψ => (h.le (h.rest ψ)).elim fun φ e => (congrFun e _).symm.trans (h.base φ),
  fun ψ => (h.exp_mem ⟨ψ, rfl⟩).elim fun φ e => (congrFun e _).symm.trans (h.base φ)⟩

def after (b : Beside H H' i f) : Beside H H' i (f.after h.hom) :=
  have base : ∀ ψ ∈ range H.hom.exp, f.exp ψ (H'.index i) = 0 := forall_mem_range.2 b.base
  ⟨.trans (SitedFieldEmbedding.ext fun _ _ _ => rfl) b.factor, b.wide, h.proj.comp b.proj, fun ψ => (congrArg h.proj (b.left _)).trans (h.left ψ),
    fun ψ => by simpa using! congrArg₂ (· + ·) (b.rest ψ) (base _ (h.le (h.rest (b.proj ψ)))), fun ψ => base _ (h.exp_mem ⟨ψ, rfl⟩)⟩

end ExponentAvoidance

namespace Beside
variable (b : Beside H H' i f) (C : H.base.Small)

variable (Q) in
set_option maxHeartbeats 800000 in
theorem eventually_wide : ∀ᶠ B in W'.models, ∀ A₀ : W.Atlas, ∀ᶠ A in W.models, ∀ (good : IsGood P H C A) (S C') (good' : IsGood Q H' C' B) (S') (Y : B.Places Q) (π : Q → P)
    (g : A₀.model.Hom Y.model (· ∘ π)), g.change = f.change → (∀ p ψ, Y.val p (f.exp ψ) = W.val (π p) ψ) → (∃ C > 0, ∀ p, ∃ x, π x = p ∧ Y.weak x ≤ C * Graph.weak p) →
      (∃ D, IsConvex D ∧ ∃ E ∈ (Halves.rest Y (H'.index i)).cone, majorant ≤ D ∘ π + E) →
        ∃ c : Core (good.fibred A.places S) (good'.fibred Y S') i π (Halves.rest Y (H'.index i)), c.change = f.change ∧
          b.gens S ⊆ range (@emb c.Λ W'.F _ _ c.consts) := by
  obtain ⟨s, span⟩ := (Module.Finite.iff_fg.1 C.chart.finite).map (f.after H.hom).exp.toRatLinearMap
  filter_upwards [eventually_products Q (H'.index i) f b.rest ((H'.eq i).symm.subst (motive := fun x : Σ 𝓕 : Factor, SitedFieldEmbedding 𝓕.F W'.Ω =>
      ∀ δ > 0, ∀ R, Variety.Cover.Tiny x.1.H (δ / 2) R → ∃ N, W.𝓚.smallness.TinySet δ N ∧ ofFEmb f.emb '' N = ofFEmb x.2 '' R)
      fun δ p R h => ⟨_, H.tiny p.le () R h, by rw [← b.factor, ofFEmb_comp, image_image]; rfl⟩),
    eventually_other Q (H'.index i), eventually_isStable, Counted.eventually_models_pairwise_piece fun _ => C.eventually_base (f.after H.hom), s.eventually_all.2 fun ψ _ => W'.eventually_mem ψ]
    with B products quot stable base mem A₀
  obtain ⟨m, pos, mem⟩ := ((eventually_gt_atTop 0).and (s.eventually_all.2 mem)).exists
  replace mem (ψ : C.V) : f.exp (H.hom.exp ψ) ∈ (B.piece m).V := (span.ge.trans (Submodule.span_le.2 mem)) ⟨ψ, ψ.2, rfl⟩
  filter_upwards [products, eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun ψ : (A₀.piece m).V => W.eventually_mem ψ]
    with A products units good S C' good' S' Y π g same val back covers
  obtain ⟨⟨_, onto, Λ, le, top, apart, Δ, fixed, point⟩, rfl, e : range (emb Λ Y.model.F) = _⟩ := b.exists_wider S good S' Y
  have gen {a} (m : a ∈ b.gens S) := e.ge (subset_field _ m)
  have low {a} (m : a ∈ others W'.toSource (H'.index i)) : emb _ W'.F a ∈ range (emb Λ Y.model.F) := e.ge <| map_mem_field _ (fun _ m => subset_field _ <| by
    obtain ⟨j, h, a, rfl⟩ := mem_iUnion₂.1 m
    obtain ⟨j, rfl⟩ | o := em (j ∈ range H'.index)
    · exact .inr (mem_iUnion₂.2 ⟨j, mt (congrArg _) h,
        (H'.eq j).symm.subst (motive := fun x : Σ 𝓕 : Factor, SitedFieldEmbedding 𝓕.F W'.Ω => ∀ a, emb _ W'.F (ofFEmb x.2 a) ∈ range (H'.f j)) (⟨·, rfl⟩) _⟩)
    exact .inl (.inl ⟨_, H'.le (H'.lower j o ((range_graph_iff _).2 ⟨_, rfl⟩)), rfl⟩)) m
  have small : ∀ a, emb (C.Field (f.after H.hom)) W'.F a = f.change.hom (emb (C.Field H.hom) W.F a) :=
    DFunLike.congr_fun (g := f.change.hom.comp (emb (C.Field H.hom) W.F)) <| Laurent.Generates.ext C.𝒮.generates fun
      | .inl a => (C.emb_compatibility _ a).trans (.trans (by rw [Source.Hom.after, ofFEmb_comp]; rfl) ((congrArg _ (C.emb_compatibility H.hom a)).trans (f.change_emb _)).symm)
      | .inr ψ => (C.emb_x _ ψ).trans ((congrArg _ (C.emb_x H.hom ψ)).trans (f.change_x _)).symm
  refine ⟨⟨⟨f.change, onto, Λ, le, top, apart, Δ, fixed, point⟩, b.change_f, good'.flows Y S' stable, fun {t} p => flow_mem e.le ?_, fun {t} p m φ => ?_, ?_, fun U u ε p => ?_,
    fun c => Kind.pull_mem g (fun n ψ _ => (units n ψ).mono fun m i => ⟨⟨ψ, i⟩, ?_, rfl⟩) (Kind.mem_all c), back, ?_,
    ⟨m, ((f.after H.hom).exp.comp C.V.subtype.toAddMonoidHom).codRestrict _ mem, ⟨fun φ => (small _).symm.trans ((congrArg (emb (C.Field (f.after H.hom)) W'.F) (C.x φ)).trans
      ((C.emb_x _ φ).trans ((B.piece m).x ⟨_, mem φ⟩).symm)), (base 0 m pos mem).congr fun _ => image_congr fun a _ => small a⟩, fun _ _ => val ..⟩, covers⟩, rfl, @gen⟩
  · rintro _ ((⟨a, m, rfl⟩ | ⟨ψ, e : _ = _, rfl⟩) | m) <;> apply gen
    exacts [.inl (.inl ⟨_, by simpa using H'.stable (t := t) (mod_cast p) _ m, (W'.flow_emb p a).symm⟩), .inl (.inr ⟨_, by simp [map_rat_smul, e], (W'.flow_x p ψ).symm⟩),
      let ⟨j, h, a, e⟩ := mem_iUnion₂.1 m; .inr (mem_iUnion₂.2 ⟨j, h, _, e ▸ ((good'.flows Y S' stable).factor p j a).symm⟩)]
  · show W'.flow t (f.change.hom ((A.piece m).chart.x φ)) = f.change.hom ((A.piece m).chart.x (t • φ))
    simp [(A.piece m).x, W'.flow_x p, map_rat_smul]
  · rintro _ _ ⟨ψ, z, m, rfl⟩ ε p
    replace z : (-ψ) (H'.index i) = 0 := by simpa
    obtain ⟨⟨k, m⟩, u, -, l, r⟩ := And.intro m.exists (W'.monos.inv (other_spec z).1)
    obtain ⟨j, sys⟩ := ((Model.tendsto_systems (X := Y.model)).1 (quot Y k _ (neg_mem m) z) ε p).exists
    exact ⟨((W'.x.val_isUnit _).mul (IsUnit.map (emb _ W'.F) ⟨⟨_, _, congrFun l j, congrFun r j⟩, rfl⟩)).unit, sys,
      by simpa [← mul_assoc, ← AddChar.map_add_eq_mul] using low ((other_spec z).2 j)⟩
  · exact (products Y _ (tens_range (X := Y.model) (L := Λ)) (fun a m => ⟨low m, fun ψ => (emb Λ Y.model.F).toRingHom.range.mul_mem
      (gen (.inl (.inr ⟨_, by simp [b.left], rfl⟩))) (low m)⟩) _ u ε p).mono fun _ ⟨_, m, h⟩ => ⟨_, m, h⟩
  · rw [same]; exact congrArg _ (((A.piece m).x _).trans ((A₀.piece n).x ψ).symm)
  convert Submodule.sum_mem _ (t := .univ) fun j _ => Kind.sup_mem (val_mem_rest Y (mem ((good.fibred A.places S).box j)) (b.base _)) (zero_mem _) using 1
  ext p; simp only [Finset.sum_apply, Pi.sup_apply, val]; rfl

end Beside
end FormsAsCovers.Summit.Far.Halves
