import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.UntwistedLattices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Code
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.CommensurableLattices

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory
open scoped NNReal

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ I : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P₂] [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]
  {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂} {τ : Twist K}

theorem Twist.Setup.deep_twist (X : τ.Setup L I) (t N c) : deep t (X.twist N c) = X.twist (deep t N) c :=
  X.map_twist X _ (U := fun _ => True) (by simp) (fun _ _ => (map_eq_zero_iff _ (mulPower_injective t)).1)
    (fun _ _ _ _ => ⟨⟨⟩, (LinearMap.map_smul ..).symm⟩) fun _ _ _ _ => ⟨⟨⟩, (LinearMap.map_smul ..).symm⟩

omit [TatePeriod] in
theorem apply_mem_span {V V' : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] [AddCommGroup V'] [Module (Bop K)ᵐᵒᵖ V'] (f : V →ₗ[UnitBallSubring₆ K] V') {A B x}
    (m : x ∈ Submodule.span (Bop K)ᵐᵒᵖ A) (h : ∀ x ∈ A, f x ∈ B) : f x ∈ Submodule.span (Bop K)ᵐᵒᵖ B :=
  Submodule.span_mono (Set.image_subset_iff.2 h) (Submodule.apply_mem_span_image_of_mem_span (⟨f.1, integral_linear_map_smul_operator f⟩ : V →ₗ[(Bop K)ᵐᵒᵖ] V') m)

omit [TatePeriod] in
theorem Pieces.Within.inf_span {M : Curves.Weights} {V : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] {φ : M.S →+* Module.End (UnitBallSubring₆ K) V} {A B C : Pieces φ}
    (h : A.Within B) : (A ⊓ C.span).Within (B ⊓ C.span) := h.imp fun _ h a => (deep_inf ..).trans_le (inf_le_inf (h a) (deep_restrict ..).le)

section

variable {A A₁ A₂ κ : Type} [Fintype A] [Fintype A₁] [Fintype A₂]

theorem Map.pull_extra {B : Type} [Fintype B] (u : A₁ ⊕ A₂ ≃ A) : Map.pull (fun a => u (.inl a)) id = (Map.pull id id).comp (Pt.extra B u).proj := rfl

theorem ThickGraphForest.close_weight (D : ThickGraphForest σ A κ) (B : Type) [Fintype B] (w) : ∃ C, Close C (Sheaf.weight B w (D.mono ∅)) (Sheaf.weight B w 1) := by
  obtain ⟨C, h⟩ := D.close
  have k {a b c x y : ℝ≥0} (l : a ≤ c * b) : x * a * y ≤ c * (x * b * y) := by grw [l]; exact le_of_eq (by ring)
  rw [ThickGraphForest.mono, Finset.prod_empty, mul_one]
  exact ⟨C, Eventually.mono h fun _ h g z => ⟨k (h (Tr.x g) (Pt.x z)).1, k (h (Tr.x g) (Pt.x z)).2⟩⟩

end

namespace Twist.Over

variable [Fintype I] (X : τ.Over L I) (X₁ : τ.Over L₁ I) (j : Cocycle σ P Γ) (ρ : σ → H → P → ℝ≥0) (j₁ : Cocycle σ P₁ Γ₁) (ρ₁ : σ → H₁ → P₁ → ℝ≥0)

abbrev margin := X.setup.smoothTwist τ.margin

abbrev degree (a : (weights I).nef) := (X.map.nef a.2.1).twist 1 * X.margin

variable [IsLamination P Γ H] [IsLamination P₁ Γ₁ H₁]

theorem obj_eq_twist (a : (weights I).nef) : X.obj j ρ a = X.setup.twist (twistLattice L j ρ (X.degree a)) (pencilDegrees a) := by
  simp only [twistLattice, Submonoid.coe_mul, Setup.smoothTwist_coe, Line.Nef.twist_coe, Prod.mk_mul_mk, Fintype.prod_prod_type, ← mul_assoc]; rfl

structure IsTest (N : twists σ P Γ H → Submodule (UnitBallSubring₆ K) L.Fun) (A : Pieces (M := weights I) ((restrictScalarsIntegral K _).comp X.act)) : Prop where
  family : L.IsFamily N
  le : N ≤ twistLattice L j ρ
  obj (a) : A.obj a = X.setup.twist (N (X.degree a)) (pencilDegrees a)
  lattices : A.Lattices
  saturated (a : (weights I).nef) : X.obj j ρ a ⊓ A.span.obj a ≤ A.obj a

structure Coding where
  π : Map P Γ H P₁ Γ₁ H₁
  spread : L₁.Fun →ₗ[(Bop K)ᵐᵒᵖ] L.Fun
  code : L.Fun →ₗ[UnitBallSubring₆ K] L₁.Fun
  map_eq : X.map = X₁.map.comp π
  code_spread (x) : code (spread x) = x
  spread_code {k x} : x ∈ L.sections (j * π.cocycle k) → spread (code x) = x
  scalar (s : Sect P₁ Γ₁ H₁) {w} (x) : 0 < w → spread (s.scalar L₁.toCuts w x) = (π.sect s).scalar L.toCuts w (spread x)
  symbol (s : Symbol K τ.sites) (a x) :
    spread (s.act L₁.toJets (X₁.copy a) (fun z k => X₁.setup.y a k z) x) = s.act L.toJets (X.copy a) (fun z k => X.setup.y a k z) (spread x)
  le : ∃ t, ∀ {k θ}, IsNefApproximable k θ → deep t ((L.lat (j * π.cocycle k) (ρ * π.weight θ)).map code) ≤ L₁.lat (j₁ * k) (ρ₁ * θ)
  ge : ∃ t, ∀ {k θ}, IsNefApproximable k θ → deep t (L₁.lat (j₁ * k) (ρ₁ * θ)) ≤ (L.lat (j * π.cocycle k) (ρ * π.weight θ)).map code

variable {X X₁ j ρ j₁ ρ₁}

theorem exists_coding [IsLamination P₂ Γ₂ H₂] {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} (h : IsProduct e L L₁ L₂) {j₂ ρ₂ C} (T : L₂.Source j₂)
    (d : Disjoint T.sites L₁.allSites) (full : T.proj = 1) (m : X.map = X₁.map.comp e.proj) (c : X.copy = X₁.copy)
    (o : ∀ a, Disjoint (X.copy a '' τ.sites) T.sites) (f₁ : IsNefApproximable j₁ ρ₁) (n : IsNef ρ₂) (w : IsMetric ρ₂) (k : j₂.Keeps ρ₂) (ej : j = e.cocycle j₁ j₂)
    (eρ : Close C ρ (e.weight ρ₁ ρ₂)) : ∃ C : X.Coding X₁ j ρ j₁ ρ₁, C.spread = h.tens T.sec ∧ ∀ x, C.code x = h.encode T x := by
  have u k : j * e.proj.cocycle k = e.cocycle (j₁ * k) j₂ := by subst ej; ext; exact mul_right_comm ..
  have v θ : Close C (ρ * e.proj.weight θ) (e.weight (ρ₁ * θ) ρ₂) := by
    rw [show e.weight (ρ₁ * θ) ρ₂ = e.weight ρ₁ ρ₂ * e.proj.weight θ from funext₃ fun _ _ _ => mul_right_comm ..]
    exact Eventually.mono eρ fun _ h g z => ⟨(mul_le_mul_left (h g z).1 _).trans_eq (mul_assoc ..), (mul_le_mul_left (h g z).2 _).trans_eq (mul_assoc ..)⟩
  refine ⟨⟨e.proj, h.tens T.sec, (h.encode T).restrictScalars _, m, h.encode_sec d full, fun {k _} m => h.sec_encode d (u k ▸ m),
    fun s _ x p => (h.scalar_sec d s p x).symm, fun s a x => ?_, ?_, ?_⟩, rfl, fun _ => rfl⟩
  · have y z : X.map.leaf z = X₁.map.leaf (e.leaf.fst z) := by rw [m]; rfl
    simp only [y, ← c]
    exact (h.symbol_sec d s (X.avoid a) (o a) (y := fun z k => X₁.setup.y a k z) (isFn_pi fun k => (X₁.setup.y a k).isFn) x).symm
  · obtain ⟨t, l⟩ := h.exists_encode_mem d (n.isNefApproximable_of_isNef k)
    refine ⟨t + C, fun f => ?_⟩
    rw [u, ← deep_deep, ← map_deep, deep_le_iff, ← L₁.lat_bulk]
    exact (Submodule.map_mono (deep_le_iff.2 ((L.lat_close (v _)).trans_eq (L.lat_bulk ..)))).trans (Submodule.map_le_iff_le_comap.2 (l (f₁.mul f)))
  · obtain ⟨t, l⟩ := h.exists_sec_mem d w k
    refine ⟨C + t, fun f => ?_⟩
    rw [u, deep_le_iff, ← map_deep, ← L.lat_bulk, bulk_add, mul_assoc]
    refine fun x m => ⟨_, ?_, h.encode_sec d full x⟩
    rw [mul_left_comm, L.lat_bulk]
    exact deep_mono le_rfl (L.lat_close (v _).symm) ((L.lat_bulk ..).le (l (f₁.mul f) x m))

namespace Coding

variable (C : X.Coding X₁ j ρ j₁ ρ₁) {N : twists σ P Γ H → Submodule (UnitBallSubring₆ K) L.Fun} {A : Pieces (M := weights I) ((restrictScalarsIntegral K _).comp X.act)}

theorem spread_scalar (s) {w} (x) (p : 0 < w) : C.spread ((X₁.map.sect s).scalar L₁.toCuts w x) = (X.map.sect s).scalar L.toCuts w (C.spread x) := by
  rw [C.scalar _ x p, C.map_eq]; rfl

theorem spread_act (s x) : C.spread (X₁.act s x) = X.act s (C.spread x) := by
  refine map_eval X₁.act X.act C.spread (U := fun _ => True) (by simp) (fun c x _ => ?_) s trivial
  rw [act_X, act_X]
  cases c <;> rw [gen, gen]; exacts [C.spread_scalar _ x one_pos, C.symbol ..]

theorem margin_eq : X.margin.1 = (C.π.cocycle X₁.margin.1.1, C.π.weight X₁.margin.1.2) := by
  have := C.map_eq
  generalize C.π = π at this
  cases X; subst this
  simp only [Setup.smoothTwist_coe, map_prod]; rfl

theorem lattices_degree_eq_lat (a) : twistLattice L j ρ (X.degree a) = L.lat (j * C.π.cocycle (X₁.degree a).1.1) (ρ * C.π.weight (X₁.degree a).1.2) := by
  simp only [twistLattice, degree, Submonoid.coe_mul, C.margin_eq, Line.Nef.twist_coe, Prod.fst_mul, Prod.snd_mul, map_mul, C.map_eq]; rfl

variable (h : X.IsTest j ρ N A)
include h

theorem spread_code_of_mem {a x} (m : x ∈ N (X.degree a)) : C.spread (C.code x) = x := C.spread_code ((C.lattices_degree_eq_lat a).le (h.le _ m)).1

theorem spread_obj {a x} (m : x ∈ A.obj a) : C.spread (C.code x) = x := by
  obtain ⟨y, rfl⟩ := X.setup.twist_le (M := fun _ => (LinearMap.range C.spread).restrictScalars _) (fun _ m => ⟨_, C.spread_code_of_mem h m.1⟩)
    (fun a b _ _ ⟨x, e⟩ => ⟨_, e ▸ C.symbol (τ.pencil b) a x⟩) _ ((h.obj a).le m)
  rw [C.code_spread]

theorem intertwines : A.Intertwines ((restrictScalarsIntegral K _).comp X₁.act) C.code := fun _ x m s => by
  change C.code (X.act s x) = X₁.act s (C.code x)
  rw [← C.code_spread (X₁.act s _), spread_act, C.spread_obj h m]

theorem injOn (a x) (m : x ∈ A.obj a) (e : C.code x = 0) : x = 0 := by rw [← C.spread_obj h m, e, map_zero]

def pieces : Pieces (M := weights I) ((restrictScalarsIntegral K _).comp X₁.act) := A.map (C.intertwines h)

theorem pieces_eq (a) : (C.pieces h).obj a = (A.obj a).map C.code := rfl

theorem mem_pieces {a x} : x ∈ (C.pieces h).obj a ↔ C.spread x ∈ A.obj a :=
  ⟨fun ⟨_, m, e⟩ => by rwa [← e, C.spread_obj h m], fun m => ⟨_, m, C.code_spread x⟩⟩

theorem lattices : (C.pieces h).Lattices := h.lattices.map (C.intertwines h) (C.injOn h)
theorem rank_pieces {e} (r : Curves.State _ _ e) : (C.pieces h).rank r = A.rank r := h.lattices.rank_map r (C.intertwines h) (C.injOn h)

theorem saturated (a : (weights I).nef) : (X.obj j ρ a).comap (C.spread.restrictScalars _) ⊓ (C.pieces h).span.obj a ≤ (C.pieces h).obj a := fun _ m =>
  (C.mem_pieces h).2 (h.saturated a ⟨m.1, apply_mem_span (C.spread.restrictScalars _) m.2 fun _ => (C.mem_pieces h).1⟩)

theorem pieces_obj (a) : (C.pieces h).obj a = X₁.setup.twist ((N (X.degree a)).map C.code) (pencilDegrees a) := by
  rw [pieces_eq, h.obj]
  refine X.setup.map_twist _ _ (U := (· ∈ Set.range C.spread)) (fun _ m => ⟨_, C.spread_code_of_mem h m⟩) (by rintro _ ⟨x, rfl⟩ e; rw [← C.code_spread x, e, map_zero]) ?_ ?_
  all_goals
    rintro a b _ ⟨x, rfl⟩
    exact ⟨⟨_, C.symbol _ a x⟩, by rw [C.code_spread]; exact (congrArg C.code (C.symbol _ a x).symm).trans (C.code_spread _)⟩

variable {p : Polarisation P₁ Γ₁} (g : IsGood p j₁ ρ₁)

theorem within_top : (C.pieces h).Within (X₁.pieces g) := C.le.imp fun t l a => by
  dsimp only; rw [pieces_obj, obj_eq_twist, Setup.deep_twist]
  exact Setup.twist_mono _ ((deep_mono le_rfl (Submodule.map_mono ((h.le _).trans_eq (C.lattices_degree_eq_lat a)))).trans (l (twists.isFair_of_mem_twists _)))

theorem top_within (e : N = twistLattice L j ρ) : (X₁.pieces g).Within (C.pieces h) := C.ge.imp fun t l a => by
  dsimp only; rw [pieces_obj, obj_eq_twist, Setup.deep_twist, e, C.lattices_degree_eq_lat]
  exact Setup.twist_mono _ (l (twists.isFair_of_mem_twists _))

end Coding
end Twist.Over
end SteinbergRankThree.Bundles
