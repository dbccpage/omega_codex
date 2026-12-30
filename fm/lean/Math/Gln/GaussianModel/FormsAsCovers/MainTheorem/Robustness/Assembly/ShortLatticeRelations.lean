import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Statement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks Submodule
open FormsAsCovers.Blur.True (Polarised)
open scoped ENNReal

theorem defect_le_of_fraction {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : QuaternionForms.Gauge R) {a s r : Module.End R V} {W : Submodule R V} (h : (a * s - r).range ≤ W)
    (U U' S : Submodule R V) : G ((U ⊓ S).map a) W ≤ G U (U'.map s) + G ((U' ⊓ S.comap s).map r) W := by
  refine (G.triangle _ ((U'.map s ⊓ S).map a) _).trans (add_le_add ((G.map_le ..).trans ?_) ?_)
  · exact (G.anti_right (le_inf inf_le_right (inf_le_left.trans inf_le_right) : U ⊓ S ⊓ U'.map s ≤ _)).trans ((G.self_inf ..).trans_le (G.mono_left inf_le_left))
  refine le_trans (G.mono_left ?_) ((G.sup_le_add ((U' ⊓ S.comap s).map r) W W).trans (by rw [G.self, add_zero]))
  rintro _ ⟨_, ⟨⟨v, m, rfl⟩, k⟩, rfl⟩; exact mem_sup.2 ⟨_, ⟨v, ⟨m, k⟩, rfl⟩, _, h ⟨v, rfl⟩, by simp⟩

variable {I K E Ω : Type} [OpField K] {e : ℕ} {Y : Polarised K Unit e} [Ring E] {R V V' : I → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)]
  [∀ q, AddCommGroup (V' q)] [∀ q, Module (R q) (V' q)] (𝓣 : Robustness.Terms E Y) (T : Limit R) (φ : E → ∀ q, Module.End (R q) (V q)) (U : ℚ → ∀ q, Submodule (R q) (V q))

structure Climbs (ℓ : ℚ → ℚ → ℝ≥0∞) : Prop where
  keeps ⦃s t z⦄ : z ∈ 𝓣.good.sec (t - s) → T.len (fun q => (U s q).map (φ z q)) (U t) = 0
  onto ⦃s t z⦄ : z ∈ 𝓣.good.sec (t - s) → IsUnit (𝓣.limit z) → T.len (U t) (fun q => (U s q).map (φ z q)) ≤ ℓ s t

namespace Climbs
variable {𝓣 T φ U} {ψ : E → ∀ q, Module.End (R q) (V' q)} {ℓ ℓ' : ℚ → ℚ → ℝ≥0∞} (h : Climbs 𝓣 T φ U ℓ)
include h

theorem congr {W} (k : ∀ t, Same T.G (T.lim (U t)) (T.lim (W t))) : Climbs 𝓣 T φ W ℓ := by
  refine ⟨fun s t z m => .trans ?_ (h.keeps m), fun s t z m u => le_of_eq_of_le ?_ (h.onto m u)⟩ <;> simp only [← T.len_lim, T.lim_map]
  exacts [(((k s).map _).eq (k t)).symm, ((k t).eq ((k s).map _)).symm]

theorem map (g : ∀ q, V q →ₗ[R q] V' q) (comm : ∀ z q, ψ z q ∘ₗ g q = g q ∘ₗ φ z q) (a : ℚ) : Climbs 𝓣 T ψ (fun t q => (U (t - a) q).map (g q)) fun s t => ℓ (s - a) (t - a) := by
  refine ⟨fun s t z m => bot_unique ((ultralimit_mono₂ fun q => ?_).trans (h.keeps (sub_sub_sub_cancel_right t s a ▸ m)).le),
    fun s t z m u => (ultralimit_mono₂ fun q => ?_).trans (h.onto (sub_sub_sub_cancel_right t s a ▸ m) u)⟩ <;> dsimp only <;> rw [← map_comp, comm, map_comp] <;> exact (T.ℓ q).map_le ..

end Climbs

theorem fraction_pair {ν : ℕ} {s : ∀ q, Module.End (R q) (V q)} {s' : ∀ q, Module.End (R q) (V' q)} {a r y : ∀ q, Module.End (R q) ((Fin ν → V q) × V' q)}
    {U₀ U₁ U} {W₀ W : ∀ q, Submodule (R q) (V' q)} {S S' : ∀ q, Submodule (R q) ((Fin ν → V q) × V' q)} {x x'}
    (h : ∀ q, a q * ((s q).compLeft (Fin ν)).prodMap (s' q) - r q = y q) (sub : T.len U₀ U₁ = 0)
    (left : T.len U (fun q => (U₀ q).map (s q)) ≤ x) (right : T.len W (fun q => .map (s' q) (W₀ q)) ≤ x') :
    T.len (fun q => ((pi .univ fun _ => U q).prod (W q) ⊓ S q).map (a q)) (fun q => S' q ⊔ (y q).range) ≤
      ν * x + x' + T.len (fun q => ((pi .univ fun _ => U₁ q).prod (W₀ q) ⊓ (S q).comap (((s q).compLeft _).prodMap (s' q))).map (r q)) S' := by
  grw [← left, ← right, ← add_zero (T.len U _), ← sub]
  simp only [Limit.len, ← ultralimit_add₂, ← ultralimit_const_mul (ENNReal.natCast_ne_top ν)]
  refine ultralimit_mono₂ fun q => (defect_le_of_fraction _ ((congrArg LinearMap.range (h q)).trans_le le_sup_right) _ _ _).trans (add_le_add ?_ ((T.ℓ q).anti_right le_sup_left))
  rw [LinearMap.prodMap_map_prod, QuaternionForms.Gauge.prod, show (pi .univ fun _ : Fin ν => U₁ q).map ((s q).compLeft _) = pi .univ fun _ => (U₁ q).map (s q) by
    ext; simp [funext_iff, Classical.skolem, forall_and], QuaternionForms.Gauge.pi, Fin.sum_const, nsmul_eq_mul]
  grw [(T.ℓ q).triangle (U q) ((U₀ q).map (s q)), (T.ℓ q).map_le]

theorem Widths.Lattices.climbs {P : Type} [Divisors P] {d} [NeZero e] {X : Summit.Model P d} {far} {Z : Widths X far} {Q c Γ} {T : Limit R} {f : Y.F →ₒ X.self.Fn}
    {act : ∀ q, X.self.Fn →+* Module.End (R q) (V q)} (L : Z.Lattices Q c T.𝒰 T.ℓ act Γ) (h : Z.Holds f Y.tower Q) :
    Climbs h.good T (fun z q => act q (Terms.seq f z (c.term q))) (c.row Q Γ) fun s t => T.len (c.row Q Γ t) (fun _ => ⊥) - T.len (c.row Q Γ s) fun _ => ⊥ := by
  have keeps {s t z} (m : z ∈ h.good.good.sec (t - s)) : T.len (fun q => (c.row Q Γ s q).map (act q (Terms.seq f z (c.term q)))) (c.row Q Γ t) = 0 := by
    simpa only [sub_add_cancel] using m.2 L s
  have self (t) := L.is_sub (t := t) (T.len_of_le fun _ => le_rfl)
  have bot (t) : (L.shadow t).IsUltralimitOf (fun _ => ⊥) ⊥ := ⟨T.len_of_le fun _ => bot_le, .of_eq (by simp)⟩
  refine ⟨fun _ _ _ => keeps, fun s t z m u => ENNReal.le_sub_of_add_le_right (L.finite s) ?_⟩
  have image := (L.is_sub (keeps m)).congr (L.action.same_map (Terms.seq f z) _)
  have inj := T.G.map_eq ((Module.End.isUnit_iff _).1 (u.map (L.ambient h).act)).1 ((L.ambient h).Γ s) ⊥
  rw [Submodule.map_bot, L.ambient_act h z] at inj
  rw [← (self t).len image, ← (self s).len (bot s), ← (self t).len (bot t)]
  exact (congrArg _ inj.symm).trans_le (T.G.add_of_le (map_le_iff_le_comap.2 (L.action.map_sub_le (keeps m))) bot_le).le

theorem Times.comm_mat {P G B 𝒮 Λ N A β : Type} [Divisors P] {d k} [NeZero e] {X : Summit.Model P d} [Grand.Variety.Consts K X.self.Fn] {S : Bridge.Whole K X.self.Fn} [Ring Λ]
    [AddCommGroup N] [Module Λ N] [AddCommGroup A] [Module Λ A] [AddCommGroup G] [Ring B] [SetLike 𝒮 B] {𝒜 : G → 𝒮} (τ : Times S Λ N A) (O V) (ρ : Sectional X 𝒜) (half)
    (base : β → G) (f : Y.F →ₒ X.self.Fn) (i U nil) (q : Ω → Fin k → _) (z) : letI C := τ.carrier O V ρ half base f i (k := k) U nil; letI s := Grand.Variety.ev^[4] z
    (τ.x s).compLeft Ω ∘ₗ C.mat q = C.mat q ∘ₗ (τ.pi _).x s := LinearMap.ext fun ξ => funext fun o => by
  simp only [LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp, Carrier.mat_apply, map_sum, half]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (((((Grand.Variety.commute_evenEmbedding_oddEmbedding z _).map Grand.Variety.ev).map Grand.Variety.ev).map Grand.Variety.ev).map τ.x).eq (ξ i)

theorem _root_.FormsAsCovers.Summit.Robustness.Carrier.top_one {G B 𝒮 Λ : Type} [Fintype Ω] [AddCommGroup G] [Module ℝ G] [Ring B] [SetLike 𝒮 B] {𝒜 : G → 𝒮} [Ring Λ] {k}
    (C : Carrier 𝒜 Λ E k) (ω b : G) (x : Row E k Ω) (t : ℚ) : ((C.lat x.src).row (((t - x.deg : ℚ) : ℝ) • ω + b)).map (C.mat x.q) = (C.top ω ⟨0, {x}, ∅⟩).row ((t : ℝ) • ω + b) := by
  simp only [Carrier.span, Sub.sum_row, iSup_singleton, Sub.map_row, Sub.twist_row]
  congr 2; push_cast; module

end FormsAsCovers.Summit.Robustness.Bridge

namespace FormsAsCovers.Summit.Robustness.Middle.Input
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Submodule FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev od)
open QuaternionForms (lies_move)
open Summit.Model.Over
open scoped ENNReal NNReal Grand.Volume
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P : Type} [Divisors P] {d N ν : ℕ}
  {X : Summit.Model P d} [Variety.Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {T : ℚ} {m : ℝ≥0} {D : Input E T m} {S : D.Sheet}
set_option maxHeartbeats 800000

abbrev Sheet.growth {Ω} (S : D.Sheet) (x : Row (Bridge.Terms E.f) S.k Ω) (b) (t : ℚ) := gap E.T.𝒰 (fun q => ((S.carrier q).lat x.src).row (degree E.ω E.base (t - x.deg) b q)) ⊥

theorem Sheet.IsBuilt.climbs (h : S.IsBuilt) {Ω} [Fintype Ω] (x : Row _ S.k Ω) (b) :
    Climbs E.terms E.T (fun z q => ((D.times q).x (ev (ev (E.letter z q)))).compLeft Ω) (S.top ⟨0, {x}, ∅⟩ · b) fun s t => S.growth x b t - S.growth x b s := by
  classical
  obtain ⟨B⟩ := h
  have k := (B.C b).steady.2.2 x.src
  have runs := E.free.relative.lattices.runs
  have same := (B.rows.same_lat E.free E.nested (fun _ => rfl) (B.eq · |>.2.2.1) x.src · b)
  obtain ⟨L, -⟩ := (k.volumes E.nested E.free.convex E.free.volumes).lattices (act := fun q => (((((D.times q).pi _).x.comp ev).comp ev).comp ev).comp ev)
    (ENNReal.mul_ne_top (by simp) k.finite) E.free.holds.nonneg ⟨runs.1, runs.2⟩ fun {_ _ s q} m => ((D.times q).pi _).maps (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ m))))
      ((lies_move _ (lies_move _ (lies_move _ (Variety.lies_ev s)))).mono (Disjoint.subset_compl_right (by
        simp only [(B.eq b).2.2.1, Set.disjoint_image_iff even.injective]
        exact Variety.disjoint_halves.mono_right (show sharedSites ⊆ .range odd from fun _ ⟨s, e⟩ => ⟨even s, e⟩))))
  have len (t) := (E.T.len_lim ..).symm.trans (((same t).eq (.of_eq rfl)).trans (gap_eq E.gauge _ fun _ => ⊥).symm)
  have := ((L.climbs E.free.holds).congr same).map (ψ := fun z q => ((D.times q).x (ev (ev (E.letter z q)))).compLeft Ω) (fun q => (B.sheet.carrier q).mat x.q)
    (fun _ q => (D.times q).comm_mat _ _ (E.ρ q) rfl _ E.f _ _ _ x.q _) x.deg
  replace := this.congr (W := (B.sheet.top ⟨0, {x}, ∅⟩ · b)) fun t => .of_eq (congrArg E.T.lim (funext fun q => (B.sheet.carrier q).top_one (E.ω q) (E.base b q) x t))
  exact ⟨this.1, fun _ _ _ m u => (this.2 m u).trans_eq (congrArg₂ (· - ·) (len _) (len _))⟩

theorem commutator_le {Λ : Type} [Ring Λ] (A : Robustness.Ambient c.R Λ) (G : QuaternionForms.Gauge Λ) {s r a : c.R} {u v : ℚ} (ms : s ∈ (sections c.R).sec u) (mr : r ∈ (sections c.R).sec v)
    (comm : Commute s a) (t) : G (A.im (ev (ev (s * r - r * s))) (A.Γ t)) ⊥ ≤ .ofReal (2 * ‖a * s - r‖) * G (A.Γ (u + v + t)) ⊥ := by
  have mem := move_sec even (move_sec even (sub_mem ((sections c.R).mul_mem ms mr) (add_comm v u ▸ (sections c.R).mul_mem mr ms)))
  refine (G.mono_left (le_inf (map_le_iff_le_comap.2 (A.maps (a := t) (b := u + v + t) (by rwa [add_sub_cancel_right]))) LinearMap.map_le_range)).trans
    ((share_le (UltraPower (Legs c) Variety.late) G A.act (fun k => A.holds ⟨k, rfl⟩ _) _).trans ?_)
  gcongr
  rw [show ∀ x : c.R, ‖ev (ev x)‖ = ‖x‖ by simp, show s * r - r * s = (a * s - r) * s - s * (a * s - r) by rw [sub_mul, mul_sub, ← mul_assoc, comm.eq]; abel]
  linarith [norm_sub_le ((a * s - r) * s) (s * (a * s - r)), OpField.rank_mul_le_left (a * s - r) s, OpField.rank_mul_le_right s (a * s - r)]

theorem Sheet.IsBuilt.defect (h : S.IsBuilt) {M : Formal _ S.k} (x : Row _ S.k M.Ω) {t e b} {s s'} (a a' r r') (R R' : ∀ _, _)
    (sub : gap E.T.𝒰 (S.top ⟨0, {x}, ∅⟩ (t - e) b) (S.top M (t - e) b) = 0) (good : s ∈ E.terms.good.sec e ∧ s' ∈ E.terms.good.sec e)
    (unit : IsUnit (E.terms.limit s) ∧ IsUnit (E.terms.limit s')) : letI φ u v q := S.both M q ν (ev (ev (E.letter u q))) (ev (ev (E.letter v q)))
    E.T.len (fun q => ((Submodule.pi .univ fun _ => S.top ⟨0, {x}, ∅⟩ t b q).prod (D.row t b q) ⊓ R q).map (φ a' a q)) (fun q => R' q ⊔ (φ (a' * s' - r') (a * s - r) q).range) ≤
      ν * (S.growth x b t - S.growth x b (t - e)) + (E.T.len (D.row t b) (fun _ => ⊥) - E.T.len (D.row (t - e) b) fun _ => ⊥) +
        E.T.len (fun q => ((Submodule.pi .univ fun _ => S.top M (t - e) b q).prod (D.row (t - e) b q) ⊓ (R q).comap (φ s' s q)).map (φ r' r q)) R' := by
  rw [← sub_sub_cancel t e] at good
  rw [gap_eq E.gauge, E.T.len_lim] at sub
  refine fraction_pair E.T (fun q => ?_) sub ((h.climbs x b).onto good.2 unit.2) (((((D.lattices b).move even).move even).climbs E.free.holds).onto good.1 unit.1)
  let ℓ := ((((ev.comp ev).comp ev).comp ev).comp (Pi.evalRingHom _ (E.clock.term q.1))).comp (Bridge.Terms.seq E.f)
  let ψ := (LinearMap.prodMapRingHom ..).comp (((onColumns (Fin ν) (onColumns M.Ω (D.times q).x)).comp ℓ).prodMap
    ((((D.times q).y.comp (QuaternionForms.moveHom (even.trans even))).comp (E.S q.1).ι.toRingHom).comp ℓ))
  exact ((ψ.map_sub ((a', a) * (s', s)) (r', r)).trans (congrArg (· - _) (ψ.map_mul ..))).symm

end FormsAsCovers.Summit.Robustness.Middle.Input
