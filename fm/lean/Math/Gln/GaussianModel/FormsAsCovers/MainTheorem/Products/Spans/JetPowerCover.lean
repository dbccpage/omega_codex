import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.RowsFromHeart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.JetRing

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Finset FormsAsCovers.Hall.Angles
open GaussianFoundations.Laurent (OpField)
open GenericFibreTheory.Rational (toQuot)
open MvPolynomial (aeval)
open scoped TensorProduct
variable {G B B' S S' k : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [Ring B'] [OpField k] {r m N n w : ℕ} {K ε ν : ℝ} {C : AddSubmonoid G} {a b s : G} {θ : ℚ}

theorem map_aeval {σ A A' : Type} [CommRing A] [CommRing A'] {Z} [Ring Z] (f : A →+* Z) (g : A' →+* Z) {x : σ → A} {y : σ → A'} (h : ∀ i, f (x i) = g (y i)) (p : MvPolynomial σ ℤ) :
    f (aeval x p) = g (aeval y p) := by induction p using MvPolynomial.induction_on <;> simp [*]

section
variable [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G → S'} [GradedRing 𝒜']
  {M : GrMod 𝒜 (ModuleCat.{0} kᵐᵒᵖ)} {μ : Type} [Fintype μ]

omit [DecidableEq G] [AddSubgroupClass S B] [AddSubgroupClass S' B'] [GradedRing 𝒜] [GradedRing 𝒜'] in
theorem Coords.From.of_equiv {M' : GrMod 𝒜' (ModuleCat.{0} kᵐᵒᵖ)} {z : Coords 𝒜 C n} {x mem} (e : ∀ a, M.obj a ≃ₗ[kᵐᵒᵖ] M'.obj a)
    (comm : ∀ i a b v, e b (M.act a b (z.x i) v) = M'.act a b (x i : Subring.center B') (e a v)) : z.From M a ↔ Coords.From (𝒜 := 𝒜') ⟨z.h, x, z.pos, mem⟩ M' a :=
  forall₂_congr fun b _ => letI E := LinearEquiv.piCongrRight fun T : Finset (Fin (n + 1)) => e (b + #T • z.h)
    have h : Coords.kos (𝒜 := 𝒜') ⟨z.h, x, z.pos, mem⟩ M' b ∘ₗ E.1 = E.1 ∘ₗ z.kos M b := LinearMap.ext fun v => funext fun U =>
      (Coords.kos_apply ..).trans (.trans (by simp [E, comm]) (congrArg (e _) (z.kos_apply v U)).symm)
    (Function.Exact.iff_of_ladder_linearEquiv h h).symm

theorem Coords.base_le (z : Coords 𝒜 C r) (x : _ → Matrix μ μ _) (e) (u : Shifted M s) (h : a + s = b) : (z.base M x e).1 a ≤ ((z.base M x e).1 b).comap ((u.app a b).compLeft μ) := by
  rw [z.base_apply (sub_add_cancel ..), z.base_apply (sub_add_cancel ..)]
  refine iSup_le fun i _ ⟨v, k⟩ => Submodule.mem_iSup_of_mem i ⟨(u.app _ _ <| v ·), funext fun j => ?_⟩
  simp only [← k, LinearMap.compLeft_apply, Function.comp_apply, mat_apply, map_sum, u.comm (a := a - e) (a' := b - e) (by grind) h]

def timesMod (𝔸 : Axes 𝒜 r) (x : Subring.center B) (g : G) : 𝟭 _ ⟶ FinPart.map (𝔸.twist kᵐᵒᵖ g) :=
  ⟨fun X => ObjectProperty.homMk (X.obj.times x g), fun _ _ f => ObjectProperty.hom_ext _ (comp_times f.hom)⟩

theorem Line.epi_times (L : Line 𝒜 r) (h : θ = 0) (X) : Epi ((timesMod (k := k) L.axes (L.cen θ 1) θ).app X) := (isFin _).ι.epi_of_epi_map <| by
  subst h; change Epi ((L.axes.toTwist _ _ _).app X.obj)
  rw [← L.eq_cen (y := 1) (x := 1) (SetLike.one_mem_graded _) (map_one (Rees.val _)), toTwist_eq, mul_of_one]; infer_instance

theorem Line.exists_spanning (L : Line 𝒜 r) {t δ : ℚ} (p : 0 < t) (q : 0 < δ) : letI s := L.levels.divisible.setting kᵐᵒᵖ one_pos
    ∃ f : Fin ((freeRingMonomialData r).k t δ) → Spans.Free r (1 * t), ∀ {X Q : s.D} (q : (s.T t).obj X ⟶ Q),
      (∀ i, (timesMod L.axes (L.cen (1 * t) (aeval (fun v => L.x v.1 v.2) (f i).1)) (1 * t)).app X ≫ q = 0) → (∀ b ∈ Set.Icc (-δ) t, ∀ j ≥ (1 : ℤ), Perp (((s.T b).obj X)⟦j⟧) Q) → q = 0 := by
  let x : Choice L.levels.divisible := ⟨fun v => L.cen v.1 (L.x v.1 v.2), fun _ => L.cen_mem .., fun a => (L.full a.2).noZero _⟩
  obtain ⟨f, h⟩ := (exists_monomials r (1 * t) δ).choose_spec
  refine ⟨f, fun y z far => ObjectProperty.hom_ext _ (h (by simpa) q x _ _ (fun i => ?_) fun b m j l =>
    one_mul b ▸ (FinPart.perp_iff.1 (far b (by simpa using m) j l)).of_iso (FinPart.shiftIso ..) (.refl _))⟩
  rw [L.eq_cen (x.eval_mem (f i)) (map_aeval L.val (Subring.center B).subtype (fun v : Var r => L.val_cen (L.mem v.1.2 v.2)) _)]
  exact congrArg (·.hom) (z i)

variable {L : Line 𝒜 r} (pos : ∀ t ≥ 0, L.deg t ∈ C) {z : Fin (r + 1) → _} {full : L.Full θ z} {F} {c : _ → _ → Matrix μ μ _} (loc : Local (R := kᵐᵒᵖ) full.coords F w c)

variable (M) in
def Local.row (a : G) : (Fin (r + 1) × μ → M.obj a) →ₗ[kᵐᵒᵖ] (F.obj (L.mod M (a + L.deg (w • θ)))).obj 0 :=
  (loc.cover _).app (-(w • θ)) 0 ∘ₗ (M.act a (L.deg (-(w • θ)) + (a + L.deg (w • θ))) 1).hom.compLeft _

theorem Local.row_natural (u : Shifted M s) (h : a + s = b) (v) :
    loc.row M b (u.app a b <| v ·) = (F.map (L.lift u (by rw [add_right_comm, h]))).app 0 (loc.row M a v) :=
  by
  refine .trans (congrArg ((loc.cover _).app _ 0) (funext fun i => ?_)) (loc.cover_natural _ _)
  exact (u.comm (b := L.deg (-(w • θ)) + (a + L.deg (w • θ))) h (by rw [← h]; abel) 1 (v i)).symm

theorem Local.row_spec (w0 : 0 < w) (forms : ∀ i j, Forms (2 * w) (c i j)) (reg : ((L.full one_pos).big pos).From M b) (high : a - (b + (9 * (r + 1) * w) • L.deg θ) ∈ C) :
    L.axes.Good (F.obj (L.mod M (a + L.deg (w • θ)))) 0 ∧ Function.Surjective (loc.row M a) ∧
      (loc.row M a).ker = ((full.big pos).base M (relation w c) ((2 * w) • L.deg θ)).1 a := by
  have good := Line.good_of_from (a := a + L.deg (w • θ)) (t := -(w • θ) - (9 * (r + 1) * w) • θ) pos reg (by convert high using 1; simp only [map_sub, map_neg, map_nsmul]; abel)
  have onto := loc.cover_onto (good.from full) w0 (b := -(w • θ)) (full.coords.up (zero_mem _) (3 * (r + 1) * w))
  have ker := loc.ker_cover (good.from full) w0 (b := -(w • θ)) (full.coords.up (zero_mem _) 0)
  rw [neg_add_cancel] at onto ker
  refine ⟨by simpa using (Model.good_iff_exact (𝔸 := L.axes) (g := 0)).2 (fun n => loc.regular (good.from full) (good.from (L.full one_pos))
    (full.coords.up (s := n • 1) (by simp) (w + 6 * (r + 1) * w) (by change 0 + n • 1 - _ = _; module))) 0, ?_⟩
  have eq (i) : (full.coords.mat (L.mod M (a + L.deg (w • θ))) (relation w c i) ((2 * w) • θ)).app (-(w • θ) - (2 * w) • θ) (-(w • θ)) =
      ((full.big pos).mat M (relation w c i) ((2 * w) • L.deg θ)).app _ _ := LinearMap.ext fun v => funext fun p => by
    rw [Coords.mat_apply, (full.big pos).mat_apply]
    refine Fintype.sum_congr _ _ fun q => ?_
    rw [Line.mod_act (full.coords.eval_mem (relation_forms forms ..)) (sub_add_cancel ..)]; congr 3
    exact map_aeval L.val (Subring.center B).subtype (fun i => L.val_cen (full.mem i)) _
  simp only [full.coords.base_apply (sub_add_cancel ..), eq] at ker
  replace ker := ker.trans ((full.big pos).base_apply (by simp only [map_sub, map_nsmul]; abel)).symm
  have key {a'} (e : a = a') {V : ModuleCat kᵐᵒᵖ} (f : (Fin (r + 1) × μ → M.obj a') →ₗ[kᵐᵒᵖ] V) (Z : GradedSubmodules (power M _)) (p : Function.Surjective f) (q : f.ker = Z.1 a') :
      Function.Surjective (f ∘ₗ (M.act a a' 1).hom.compLeft _) ∧ (f ∘ₗ (M.act a a' 1).hom.compLeft _).ker = Z.1 a := by subst e; rw [M.act_one]; exact ⟨p, q⟩
  exact key (by rw [map_neg]; abel) _ _ onto ker
end

variable {𝒜 : G → AddSubgroup B} [GradedRing 𝒜] {J : Jets m N} {W : GrMod 𝒜 (ModuleCat.{0} kᵐᵒᵖ)} {M : GrMod (J.grade 𝒜) (ModuleCat.{0} kᵐᵒᵖ)} {κ μ : Type} [Fintype μ]

theorem Spanning.full {L : Line 𝒜 r} {z : Fin (n + 1) → _} (h : Spanning 𝒜 L.deg θ z) (J : Jets m N) : (J.line L).Full θ (J.cen ∘ z) :=
  .of_spans h.1 (fun i => J.tmul_mem 1 (h.2.1 i)) <| h.2.2.mono fun _ k y m => by
    choose c mem e using fun α => k _ (J.coord_mem m α)
    refine ⟨fun i => ∑ α, J.basis α ⊗ₜ c α i, fun i => sum_mem fun α _ => J.tmul_mem _ (mem α i), J.ext fun α => ?_⟩
    rw [map_sum, ← e]; simp only [Function.comp_apply, J.coe_cen, J.coord_mul, J.coord_sum]

structure Cover (Op : ∀ ⦃s⦄, Shifted W s → Prop) (M : GrMod (J.grade 𝒜) (ModuleCat.{0} kᵐᵒᵖ)) (κ : Type) where
  map (a : G) : W.obj a →ₗ[kᵐᵒᵖ] κ → M.obj a
  onto (a : G) : Function.Surjective (map a)
  comm (a b : G) (x : B) (v : W.obj a) : map b (W.act a b x v) = (power M κ).act a b (1 ⊗ₜ x) (map a v)
  op {s : G} {u : Shifted W s} : Op u → ∃ u' : Shifted M s, ∀ {a b}, a + s = b → ∀ v, map b (u.app a b v) = fun i => u'.app a b (map a v i)

namespace Cover
variable {Op : ∀ ⦃s⦄, Shifted W s → Prop}

def comap (p : Cover Op M κ) (Z : GradedSubmodules (power M κ)) : GradedSubmodules W := ⟨fun a => (Z.1 a).comap (p.map a), fun a b x v h => show p.map b _ ∈ Z.1 b from (p.comm a b x v).symm ▸ GradedSubmodules.act_mem Z h b _⟩

abbrev _root_.FormsAsCovers.Summit.Products.Spans.Jets.coords (J : Jets m N) (z : Coords 𝒜 C n) : Coords (J.grade 𝒜) C n := ⟨z.h, fun i => J.cen (z.x i), z.pos, fun i => J.tmul_mem 1 (z.mem i)⟩

theorem from_comap (p : Cover Op M κ) {Z} {z : Coords 𝒜 C n} (h : (J.coords z).From (GradedSubmodules.quot Z) a) :
    z.From (GradedSubmodules.quot (p.comap Z)) a :=
  (Coords.From.of_equiv (M' := GradedSubmodules.quot Z) (fun a => .ofBijective (Submodule.mapQ _ (Z.1 a) (p.map a) le_rfl)
    ⟨LinearMap.ker_eq_bot.1 (by simp [Submodule.ker_mapQ]), Quotient.ind ((p.onto a).forall.2 fun v => ⟨Submodule.Quotient.mk v, rfl⟩)⟩)
    fun i a b => by rintro ⟨v⟩; exact congrArg (Z.1 b).mkQ (p.comm a b (z.x i) v)).2 h

set_option maxHeartbeats 800000 in
theorem nonempty_view {L : Line 𝒜 r} {own : Subring B} (ours : ∀ t > 0, ∀ i, (L.x t i).1 ∈ own)
    (O : HeartRankDatum (J.line L) k K ε ν) {z : Fin (r + 1) → _} {full : (J.line L).Full θ z} {c : _ → _ → Matrix μ μ _}
    (loc : Local full.coords O.F w c) (p : Cover Op M (Fin (r + 1) × μ)) {Δ : Set G} {Z : GradedSubmodules (power M (Fin (r + 1) × μ))}
    (good : ∀ a : Δ, (J.line L).axes.Good (O.F.obj ((J.line L).mod M (a + (J.line L).deg (w • θ)))) 0)
    (fin : ∀ a : Δ, isFin _ (((J.line L).axes.of _).obj ((J.line L).mod M (a + (J.line L).deg (w • θ)))))
    (keeps : ∀ {s} (u : Shifted M s) {a b}, a + s = b → Z.1 a ≤ (Z.1 b).comap ((u.app a b).compLeft _))
    (e : ∀ a : Δ, (GradedSubmodules.quot (p.comap Z)).obj a ≅ (O.F.obj ((J.line L).mod M (a + (J.line L).deg (w • θ)))).obj 0)
    (he : ∀ a v, (e a).hom (Submodule.Quotient.mk v) = loc.row M a (p.map a v)) : Nonempty (View O.sight (p.comap Z) Op L.deg Δ own) := by
  let ob (a : Δ) : (J.line L).axes.Mod kᵐᵒᵖ := ⟨_, fin a⟩
  let iso (a : Δ) : _ ≅ O.sight.H.obj (ob a) := O.iso (good a) (fin a) (e a)
  let lift {s} (u : Shifted M s) {a b : Δ} (h : a + s = b) : ob a ⟶ ob b := ObjectProperty.homMk (((J.line L).axes.of _).map ((J.line L).lift u (by rw [add_right_comm, h])))
  have comm {s} (u : Shifted M s) {a b : Δ} (h : a + s = b) {f : (GradedSubmodules.quot (p.comap Z)).obj a ⟶ (GradedSubmodules.quot (p.comap Z)).obj b} (g : W.obj a → W.obj b)
      (mk : ∀ v, f (Submodule.Quotient.mk v) = Submodule.Quotient.mk (g v)) (eq : ∀ v, p.map b (g v) = fun i => u.app a b (p.map a v i)) :
      (toQuot _).map f ≫ (iso b).hom = (iso a).hom ≫ O.sight.H.map (lift u h) := by
    refine O.iso_comm (good a) (good b) (fin a) (fin b) (e a) (e b) ((J.line L).lift u (by rw [add_right_comm, h])) (f := f) fun v => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [mk, he b, he a, eq]; exact loc.row_natural u h _
  refine ⟨⟨ob, iso, fun op h v m => (p.op op).elim fun u e => Submodule.mem_comap.2 (Submodule.mem_comap.2 ((e h v).symm ▸ keeps u h m)), fun op h => (p.op op).elim fun u e => ⟨_, comm u h _ (fun _ => rfl) (e h)⟩,
    fun z a b => lift (.central M (b - a) (J.cen z)) (add_sub_cancel ..), fun z a b => comm (.central M (b - a) (J.cen z)) (add_sub_cancel ..) (W.act a b z) (fun _ => rfl) (p.comm a b z),
    fun {a b t} h => ObjectProperty.isoMk _ ((J.line L).turn (t := 1 * t) (by rw [one_mul, add_right_comm, h])),
    fun z t => timesMod _ ((J.line L).cen (1 * t) (J.cen z)) (1 * t), fun h m => ObjectProperty.hom_ext _ ((J.line L).times_turn (by rw [one_mul]; exact J.tmul_mem 1 m) ..),
    fun X => ?_, fun {t δ} t0 δ0 => ?_, fun {n θ t z g} span hg => ?_, fun a => ?_⟩⟩
  · rw [J.cen.map_one]; exact (J.line L).epi_times (mul_zero 1) X
  · obtain ⟨f, h⟩ := (J.line L).exists_spanning (k := k) t0 δ0
    refine ⟨fun i => aeval (fun v => L.x v.1 v.2) (f i).1, fun i => ⟨by simpa using aeval_mem (𝒜 := 𝒜) L.deg (fun v : Var r => L.mem v.1.2 v.2) (f i).2, ?_⟩,
      fun q z => h q fun i => ?_⟩
    · exact MvPolynomial.eval₂_mem (s := own.comap (Subring.center B).subtype) (fun _ _ => intCast_mem _ _) fun v => ours _ v.1.2 _
    rw [← z i, map_aeval J.cen (.id _) fun _ => rfl]; rfl
  · have full := span.full J
    replace hg (T) : 1 * g T = t + #T • θ := (one_mul _).trans (hg T)
    refine ⟨fun T U => mulMod _ _ (Koszul.coef full.coords.x U T) (1 * g T) (1 * g U), fun {T U _ _ _} h h' => ?_, (full.noZero _).exists_cycles (g := (1 * g ·)) hg⟩
    have m := coef_mem (z := full.coords) hg U T
    have e : Rees.val _ (Koszul.coef full.coords.x U T).1 = (J.cen (Koszul.coef z U T)).1 :=
      map_coef (J.line L).val ((Subring.center (J.Λ ⊗[ℤ] B)).subtype.comp J.cen) (fun i => Line.val_cen _ (full.mem i)) U T
    dsimp only; rw [Line.eq_cen _ m e]; exact ObjectProperty.hom_ext _ ((J.line L).mul_turn (e ▸ Rees.val_mem m) ..)
  · rw [objectLength_congr (e a)]
    exact (O.pure (good a) (fin a)).mono (fun _ => le_rfl) (by linarith [mul_nonneg O.pos.1.le (O.sight.τ.mass_nonneg (ob a))])

theorem exists_view {L : Line 𝒜 r} {own : Subring B} (ours : ∀ t > 0, ∀ i, (L.x t i).1 ∈ own)
    (pos : ∀ t ≥ 0, (J.line L).deg t ∈ C) (O : HeartRankDatum (J.line L) k K ε ν) {z : Fin (r + 1) → _} {full : (J.line L).Full θ z} {c : _ → _ → Matrix μ μ _}
    (loc : Local full.coords O.F w c) (w0 : 0 < w) (forms : ∀ i j, Forms (2 * w) (c i j)) (p : Cover Op M (Fin (r + 1) × μ))
    (reg : (((J.line L).full one_pos).big pos).From M b) (fin : ∀ a, elen (M.obj a) ≠ ⊤) :
    letI Z := p.comap ((full.big pos).base M (relation w c) ((2 * w) • L.deg θ)); letI Δ := {a | a - (b + (9 * (r + 1) * w) • L.deg θ) ∈ C}
    Nonempty (View O.sight Z Op L.deg Δ own) ∧ ∀ a ∈ Δ, elen ((GradedSubmodules.quot Z).obj a) = elen ((O.F.obj ((J.line L).mod M (a + L.deg (w • θ)))).obj 0) := by
  choose good onto ker using fun a : {a | a - (b + (9 * (r + 1) * w) • L.deg θ) ∈ C} => loc.row_spec pos w0 forms reg a.2
  replace fin (a : {a | a - (b + (9 * (r + 1) * w) • L.deg θ) ∈ C}) := (Line.good_of_from (L := J.line L) (a := a + L.deg (w • θ)) (t := -(w • θ) - (9 * (r + 1) * w) • θ) pos reg
    (Set.mem_of_eq_of_mem (by simp only [map_sub, map_neg, map_nsmul]; abel) a.2.out)).isFin fin
  let e (a : {a | a - (b + (9 * (r + 1) * w) • L.deg θ) ∈ C}) :=
    (Submodule.quotEquivOfEq _ _ (congrArg (Submodule.comap (p.map a)) (ker a).symm) ≪≫ₗ (loc.row M a ∘ₗ p.map a).quotKerEquivOfSurjective ((onto a).comp (p.onto a))).toModuleIso
  exact ⟨p.nonempty_view ours O loc good fin (fun u _ _ => Coords.base_le _ _ _ u) e fun _ _ => rfl, fun a m => objectLength_congr (e ⟨a, m⟩)⟩

end Cover
end FormsAsCovers.Summit.Products.Spans
