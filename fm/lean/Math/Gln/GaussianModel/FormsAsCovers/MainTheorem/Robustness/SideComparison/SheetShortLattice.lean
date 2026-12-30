import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.CountableFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLatticeRelation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.SheetData

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Submodule Topology FormsAsCovers.Summit.Robustness.Bridge Join
open GaussianFoundations.TestsBoundedBy (even odd halves)
open Grand.Variety (ev od emb)
open Summit.Model.Over (move_mem_sections_of_mem emb_const_mem_sections)
open QuaternionForms (lies_move)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume
variable {P : Type} [Divisors P] {d N : ℕ} {X : Summit.Model P d}

theorem Middle.exists_zone (F : Type) [OpField F] : ∃ J : Site ↪ Site, Set.range J ⊆ zone ∧ ∀ z : F, QuaternionForms.move J (ev z) = ev (ev (ev (ev z))) ∧ QuaternionForms.move J (od z) = od (ev z) := by
  let e := even.trans (even.trans (even.trans even))
  refine ⟨halves.symm.toEmbedding.trans ⟨_, e.injective.sumElim (even.trans odd).injective fun _ _ => (odd_ne _ _).symm⟩, Set.range_subset_iff.2 fun s => ?_, fun z => ?_⟩
  · change Sum.elim _ _ (halves.symm s) ∈ _
    obtain s | s := halves.symm s; exacts [.inr ⟨_, ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩, rfl⟩, .inl ⟨_, rfl⟩]
  simp only [ev, od, QuaternionForms.moveHom_apply, Variety.move_move']
  constructor <;> congr 1 <;> ext s <;> exact congrArg (Sum.elim _ _) (halves.symm_apply_apply _)

theorem Bridge.Times.zone_maps {K G B 𝒮 Λ V A β Ω : Type} [OpField K] {e k} [NeZero e] {Y : Blur.True.Polarised K Unit e} [Variety.Consts K X.self.Fn] {S : Bridge.Whole K X.self.Fn}
    [Ring Λ] [AddCommGroup V] [Module Λ V] [AddCommGroup A] [Module Λ A] [AddCommGroup G] [Module ℝ G] [Ring B] [SetLike 𝒮 B] {𝒜 : G → 𝒮} (τ : Times S Λ V A) (O)
    (ρ : Sectional X 𝒜) (half) (base : β → G) (f : Y.F →ₒ X.self.Fn) (i U nil) {s} (m : s ∈ X.self.secs 0) (on : Lies Middle.zone s) (ω a) (R : Set (Row _ k Ω)) (g) :
    letI C := ((τ.carrier O sharedSites ρ half base f i U nil).span ω a R).row g; C ≤ C.comap ((τ.x s).compLeft Ω) := iSup₂_le fun x k => by
  have apart : Disjoint Middle.zone (S.J '' (even '' (even '' .range odd))) := by rw [half]; exact Middle.zone_apart (by simp)
  rintro _ ⟨ξ, l, rfl⟩
  refine mem_iSup_of_mem x (mem_iSup_of_mem k ⟨(τ.pi _).x s ξ, SetLike.le_def.1 (iSup_le fun b => ((τ.pi _).maps m (on.mono (apart.mono_right ?_).subset_compl_right)).trans
    (comap_mono (le_iSup_of_le b ((τ.pi _).prod_mono (zero_add _).le)))) l, funext fun o => ?_⟩)
  · exact Set.image_mono (Set.image_mono (Set.image_mono fun _ ⟨s, e⟩ => ⟨even s, e⟩))
  simp only [LinearMap.compLeft_apply, Function.comp, Carrier.mat_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun ((on.apart (lies_move _ (lies_move _ (lies_move _ (Variety.lies_range_odd_oddEmbedding _)))) apart).commute.map τ.x).eq.symm (ξ i)

theorem Join.eventually_step (k : ℕ) (C τ : ℝ) {δ : ℝ} (pos : 0 < δ) : ∀ᶠ e : ℚ in 𝓝 0, ∀ t ∈ Icc 0 τ, ∀ s ∈ Icc 0 t, t - s ≤ e → C * (t ^ k - s ^ k) ≤ δ := by
  obtain ⟨x, z, h⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_Icc (a := 0) (b := τ)).uniformContinuousOn_of_continuous (f := (C * · ^ k)) (by fun_prop)) δ pos
  exact ((Rat.continuous_coe_real.tendsto 0).eventually_le_const (u := x) (by simpa)).mono fun e l t m s i near => (mul_sub ..).trans_le
    (le_of_abs_le (h t m s ⟨i.1, i.2.trans m.2⟩ ((abs_of_nonneg (sub_nonneg.2 i.2)).trans_le (near.trans l))))

theorem Join.len_box {I : Type} {R V W : I → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] [∀ q, AddCommGroup (W q)] [∀ q, Module (R q) (W q)]
    (T : Bridge.Limit R) (ν : ℕ) (f : ∀ q, Module.End (R q) (V q)) (g : ∀ q, Module.End (R q) (W q)) (A A' : ∀ q, Submodule (R q) (V q)) (B B' : ∀ q, Submodule (R q) (W q)) :
    letI U q := ((pi .univ fun _ : Fin ν => A q).prod (B q)).map (((f q).compLeft _).prodMap (g q)); letI U' q := (pi .univ fun _ : Fin ν => A' q).prod (B' q)
    T.len U U' = ν * T.len (fun q => (A q).map (f q)) A' + T.len (fun q => (B q).map (g q)) B' ∧
      T.len U' U = ν * T.len A' (fun q => (A q).map (f q)) + T.len B' fun q => (B q).map (g q) := by
  have eq (q : I) : (pi .univ fun _ : Fin ν => A q).map ((f q).compLeft _) = pi .univ fun _ => (A q).map (f q) := by ext; simp [funext_iff, Classical.skolem, forall_and]
  simp [Limit.len, LinearMap.prodMap_map_prod, eq, ultralimit_add₂, ultralimit_const_mul]

theorem Bridge.Climbs.box {I K E : Type} [OpField K] [Ring E] {e} {Y : Blur.True.Polarised K Unit e} {𝓣 : Robustness.Terms E Y} {R V W : I → Type} [∀ q, Ring (R q)]
    [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] [∀ q, AddCommGroup (W q)] [∀ q, Module (R q) (W q)] {T : Bridge.Limit R} {φ ψ A B x y} (h : Climbs (V := V) 𝓣 T φ A x)
    (k : Climbs (V := W) 𝓣 T ψ B y) (ν : ℕ) {s t r r'} (m : r ∈ 𝓣.good.sec (t - s) ∧ r' ∈ 𝓣.good.sec (t - s)) :
    letI U q := ((pi .univ fun _ : Fin ν => A s q).prod (B s q)).map (((φ r' q).compLeft _).prodMap (ψ r q)); letI U' q := (pi .univ fun _ : Fin ν => A t q).prod (B t q)
    T.len U U' = 0 ∧ (IsUnit (𝓣.limit r) ∧ IsUnit (𝓣.limit r') → T.len U' U ≤ ν * x s t + y s t) :=
  have l := len_box T ν (φ r') (ψ r) (A s) (A t) (B s) (B t)
  ⟨l.1.trans (by simp [h.keeps m.2, k.keeps m.1]), fun u => l.2.trans_le (add_le_add (mul_le_mul' le_rfl (h.onto m.2 u.2)) (k.onto m.1 u.1))⟩

namespace Middle.Input
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Legs c) X.self.Fn] {far : Bool}
  {E : Scene c X N far} {T t a w τ : ℚ} {m K δ : ℝ≥0} {D : Input E T m} {b b' : E.β}
local notation "𝔽" => X.self.Fn
set_option maxHeartbeats 400000

variable (D) in
theorem climbs (b) : Climbs E.terms E.T (fun z q => onValues E.S E.R D.V q (E.letter z q)) (D.row · b)
    fun s t => E.T.len (D.row t b) (fun _ => ⊥) - E.T.len (D.row s b) fun _ => ⊥ := by
  have := Widths.Lattices.climbs (T := E.T) (Y := c.M.X) (((D.lattices b).move even).move even) E.free.holds
  exact this

theorem len_ambient (z : 0 ≤ t) : E.T.G ((D.ambient b).Γ t) ⊥ = .ofReal (D.rank b * c.M.X.tower.v * t ^ (2 * frank n - 2)) := by
  refine ((Ambient.IsShort.le ⟨_, le_rfl, D.free b⟩ t).antisymm ((D.free b).len t)).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
  exact congrArg _ ((Models.len_Γ (X := c.M.X) t).trans (by rw [max_eq_left (Rat.cast_nonneg.2 z)]))

theorem len_row (z : 0 ≤ t) : E.T.len (D.row t b) (fun _ => ⊥) = .ofReal (D.rank b * c.M.X.tower.v * t ^ (2 * frank n - 2)) :=
  (((D.lattices b).is_sub (t := t) (E.T.len_of_le fun _ => le_rfl)).len (Y := ⊥) ⟨E.T.len_of_le fun _ => bot_le, .of_eq (by simp)⟩).symm.trans (len_ambient z)

namespace Sheet
variable (S : D.Sheet) (M : Formal (Bridge.Terms E.f) S.k) (ν : ℕ) (x : Row (Bridge.Terms E.f) S.k M.Ω)

def pair (J : 𝔽 →+* 𝔽) (q : E.I × ℕ) : 𝔽 × 𝔽 →+* Module.End (E.R q) ((Fin ν → M.Ω → (S.carrier q).V) × D.V q) :=
  (LinearMap.prodMapRingHom ..).comp (((onColumns (Fin ν) (onColumns M.Ω (D.times q).x)).comp J).prodMap
    ((((D.times q).y.comp (QuaternionForms.moveHom (even.trans even))).comp (E.S q.1).ι.toRingHom).comp J))

abbrev box (t : ℚ) (b : E.β) (q : E.I × ℕ) : Submodule (E.R q) ((Fin ν → M.Ω → (S.carrier q).V) × D.V q) :=
  (Submodule.pi .univ fun _ : Fin ν => S.top ⟨0, {x}, ∅⟩ t b q).prod (D.row t b q)

abbrev terms (r' r : Robustness.Bridge.Terms E.f) (q : E.I × ℕ) : Module.End (E.R q) ((Fin ν → M.Ω → (S.carrier q).V) × D.V q) :=
  S.both M q ν (Variety.ev (Variety.ev (E.letter r' q))) (Variety.ev (Variety.ev (E.letter r q)))

variable {S M ν x}

theorem row_const (J : Site ↪ Site) (k t b q) : ∀ ξ ∈ D.row t b q, (S.pair M ν (QuaternionForms.moveHom J) q (emb X.self.C _ k, emb X.self.C _ k) (0, ξ)).2 ∈ D.row t b q := fun ξ m => by
  obtain ⟨z, e⟩ := (E.F q.1).plain.consts ▸ (E.F q.1).plain.const (QuaternionForms.move J k)
  refine Set.mem_of_eq_of_mem (congrArg (a₁ := QuaternionForms.move (even.trans even) ((E.S q.1).ι (QuaternionForms.move J (emb X.self.C _ k)))) (· • ξ) ?_)
    (Whole.full_parts D t q b (QuaternionForms.move (even.trans even) z) ξ m)
  exact (congrArg (QuaternionForms.move _) ((congrArg _ (Diagonal.True.hom_move ..).symm).trans e.symm)).trans (Diagonal.True.hom_move ..).symm

theorem box_full {J : Site ↪ Site} (on : Set.range J ⊆ zone) (t b q k) :
    S.box M ν x t b q ≤ (S.box M ν x t b q).comap (S.pair M ν (QuaternionForms.moveHom J) q (emb X.self.C _ k, emb X.self.C _ k)) := fun _ m =>
  ⟨fun i o => (D.times q).zone_maps _ (E.ρ q) rfl _ E.f _ _ _ (move_mem_sections_of_mem J (emb_const_mem_sections k)) ((Far.Halves.Kept.lies_range J _).mono on) _ _ _ _ (m.1 i o),
    row_const (S := S) (M := M) (ν := ν) J k t b q _ m.2⟩

theorem IsBuilt.box_keeps (h : S.IsBuilt) {s t r r'} (m : r ∈ E.terms.good.sec (t - s) ∧ r' ∈ E.terms.good.sec (t - s)) :
    E.T.len (fun q => (S.box M ν x s b q).map (S.terms M ν r' r q)) (S.box M ν x t b) = 0 :=
  by have := ((h.climbs x b).box (D.climbs b) ν m).1; exact this

theorem IsBuilt.box_onto (h : S.IsBuilt) {s t r r'} (m : r ∈ E.terms.good.sec (t - s) ∧ r' ∈ E.terms.good.sec (t - s)) (unit : IsUnit (E.terms.limit r) ∧ IsUnit (E.terms.limit r')) :
    E.T.len (S.box M ν x t b) (fun q => (S.box M ν x s b q).map (S.terms M ν r' r q)) ≤
      ν * (S.growth x b t - S.growth x b s) + (E.T.len (D.row t b) (fun _ => ⊥) - E.T.len (D.row s b) fun _ => ⊥) :=
  by have := ((h.climbs x b).box (D.climbs b) ν m).2 unit; exact this

end Sheet
end Middle.Input
end FormsAsCovers.Summit.Robustness
