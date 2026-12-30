import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.GradedModules
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.IsogenyTwist
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Main

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Equiv MulOpposite
open scoped NNReal

section Free

variable {A ι : Type*} [Ring A]

theorem commute_rat (c : ℚ →+* A) (q : ℚ) (x : A) : Commute (c q) x := by
  have : Commute (Units.map c.toMonoidHom (.mk0 (q.den : ℚ) (by simp))).1 x := by simpa using Nat.cast_commute q.den x
  rw [← q.num_div_den, div_eq_mul_inv, map_mul, map_intCast]; exact (Int.cast_commute ..).mul_left this.units_inv_left

open scoped IsMulCommutative in
theorem exists_eval (c : ℚ →+* A) {x : ι → A} (h : ∀ a b, Commute (x a) (x b)) : ∃ φ : MvPolynomial ι ℚ →+* A, ∀ a, φ (.X a) = x a := by
  have := Subring.isMulCommutative_closure (s := .range c ∪ .range x) <| by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
    all_goals try intro _
    exacts [commute_rat .., commute_rat .., (commute_rat ..).symm, h a b]
  exact ⟨(Subring.closure (.range c ∪ .range x)).subtype.comp (MvPolynomial.eval₂Hom (c.codRestrict _ fun q => Subring.subset_closure (.inl ⟨q, rfl⟩))
    fun a => ⟨_, Subring.subset_closure (.inr ⟨a, rfl⟩)⟩), by simp⟩

theorem map_eval {R V V' : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] (φ : MvPolynomial ι ℚ →+* Module.End R V)
    (φ' : MvPolynomial ι ℚ →+* Module.End R V') (f : V →ₗ[R] V') {U : V → Prop} (u : ∀ s x, U x → U (φ s x))
    (h : ∀ a x, U x → f (φ (.X a) x) = φ' (.X a) (f x)) (s) {x} (m : U x) : f (φ s x) = φ' s (f x) := by
  induction s using MvPolynomial.induction_on generalizing x with
  | C q =>
    let := Module.compHom V (φ.comp MvPolynomial.C)
    let := Module.compHom V' (φ'.comp MvPolynomial.C)
    exact map_rat_smul f q x
  | add _ _ a b => simp [a m, b m]
  | mul_X _ a k => simp [k (u _ _ m), h a x m]

end Free

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P' Γ' H' I : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [Leaf P'] [TopologicalSpace H'] [MeasureSpace H'] [Group Γ'] [MulAction Γ' P']
  [MulAction Γ' H'] {τ : Twist K} {L : Label K P Γ H} {L' : Label K P' Γ' H'} {p : Polarisation P Γ} {j k : Cocycle σ P Γ}
  {ρ θ : σ → H → P → ℝ≥0} {x : L.Fun} {Φ : L.End} {c : I →₀ ℕ}

variable (K) in
@[simps] def restrictScalarsIntegral (V : Type*) [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] : Module.End (Bop K)ᵐᵒᵖ V →+* Module.End (UnitBallSubring₆ K) V :=
  ⟨⟨⟨(·.restrictScalars _), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

namespace Twist.Setup

variable (X : τ.Setup L I) {N N' : Submodule (UnitBallSubring₆ K) L.Fun}

theorem mem_solutions : x ∈ X.solutions ↔ ∀ a b, X.eqn a b x = 0 := by simp [solutions]

@[gcongr] theorem twist_mono (h : N ≤ N') : X.twist N c ≤ X.twist N' c := by unfold twist; gcongr

theorem pencil_mem (a b) (m : x ∈ X.twist N c) : X.pencil a b x ∈ X.twist N (.single a 1 + c) :=
  (iSup₂_le fun l e => Submodule.map_le_iff_le_comap.1 (le_iSup₂_of_le ((a, b) :: l) (by simp [← e]) (Submodule.map_comp ..).ge) :
    X.twist N c ≤ (X.twist N (.single a 1 + c)).comap ((X.pencil a b).restrictScalars _)) m

theorem twist_le {M : (I →₀ ℕ) → Submodule (UnitBallSubring₆ K) L.Fun} (z : N ⊓ X.solutions ≤ M 0) (s : ∀ a b c, ∀ x ∈ M c, X.pencil a b x ∈ M (.single a 1 + c))
    (c) : X.twist N c ≤ M c := iSup₂_le fun l e => by
  rintro _ ⟨x, m, rfl⟩; subst e
  induction l with
  | nil => exact z m
  | cons e l h => exact s _ _ _ _ h

@[simp] theorem twist_zero : X.twist N 0 = N ⊓ X.solutions := le_antisymm
  (iSup₂_le fun l e => by cases l; exacts [(Submodule.map_id _).le, by simp at e]) (le_iSup₂_of_le [] rfl (Submodule.map_id _).ge)

theorem twist_succ (h : ∀ a b a' b', Commute (X.pencil a b) (X.pencil a' b')) (a) :
    X.twist N (.single a 1 + c) = ⨆ b, (X.twist N c).map ((X.pencil a b).restrictScalars _) := by
  refine le_antisymm (iSup₂_le fun l e => ?_) (iSup_le fun b => Submodule.map_le_iff_le_comap.2 fun _ => X.pencil_mem a b)
  obtain ⟨b, m⟩ : ∃ b, (a, b) ∈ l := by_contra fun n => by
    have := map_list_sum (Finsupp.applyAddHom (M := ℕ) a) (l.map fun e => Finsupp.single e.1 1)
    rw [e, List.map_map] at this
    simpa using this.trans (List.sum_eq_zero (List.forall_mem_map.2 fun e m => Finsupp.single_eq_of_ne fun k => n ⟨e.2, k ▸ m⟩))
  obtain ⟨s, t, rfl⟩ := List.append_of_mem m
  rw [(List.perm_middle.map _).sum_eq] at e
  rw [(List.perm_middle.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => h ..))]
  exact le_iSup_of_le b fun _ ⟨x, m, r⟩ => ⟨_, Submodule.mem_iSup_of_mem (s ++ t) (Submodule.mem_iSup_of_mem (add_left_cancel e) ⟨x, m, rfl⟩), r⟩

theorem map_twist (X' : τ.Setup L' I) (f : L.Fun →ₗ[UnitBallSubring₆ K] L'.Fun) {U : L.Fun → Prop} (l : ∀ x ∈ N, U x) (i : ∀ x, U x → f x = 0 → x = 0)
    (e : ∀ a b x, U x → U (X.eqn a b x) ∧ f (X.eqn a b x) = X'.eqn a b (f x))
    (p : ∀ a b x, U x → U (X.pencil a b x) ∧ f (X.pencil a b x) = X'.pencil a b (f x)) : (X.twist N c).map f = X'.twist (N.map f) c := by
  have s : N.map f ⊓ X'.solutions = (N ⊓ X.solutions).map f := by
    rw [Submodule.map_inf_eq_map_inf_comap]; congr 1; ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap, mem_solutions]
    exact and_congr_right fun m => forall₂_congr fun a b => (e a b x (l x m)).2 ▸ ⟨i _ (e a b x (l x m)).1, by simp +contextual⟩
  have t (v : List (I × Fin 2)) {x} (m : U x) : U ((v.map fun e => X.pencil e.1 e.2).prod x) ∧
      f ((v.map fun e => X.pencil e.1 e.2).prod x) = (v.map fun e => X'.pencil e.1 e.2).prod (f x) := by
    induction v with
    | nil => exact ⟨m, rfl⟩
    | cons _ _ h => exact (p _ _ _ h.1).imp id (·.trans (congrArg _ h.2))
  simp only [twist, s, Submodule.map_iSup, ← Submodule.map_comp]
  exact iSup_congr fun v => iSup_congr fun _ => SetLike.coe_injective (Set.image_congr fun x m => (t v (l x m.1)).2)

theorem avoids (s : Symbol K τ.sites) (a k) : L.Avoids (X.copy a • s.coeff k) := ⟨_, (s.on_coeff k).perm _, X.avoid a⟩

structure Central (Φ : L.End) : Prop where
  mul {f} : IsMult f → Commute Φ (L.mul f)
  left (a) {u : Bop K} : u.On (X.copy a '' τ.sites) → Commute Φ (L.left u)

theorem central_scalar [IsFoliation P Γ H] (s : Sect P Γ H) {w} (h : 0 < w) : X.Central (s.scalar L.toCuts w) :=
  have := (IsFoliation.transversal (P := P) (Γ := Γ) (H := H)).borel
  ⟨(s.isScalar h).commute_mul, fun a _ o => s.commute_left h ⟨_, o, X.avoid a⟩⟩

theorem central_only (Z) : X.Central (L.only Z) := ⟨fun m => LinearMap.ext (L.only_mul Z m), fun a u o => by
  have f := Cuts.Avoids.off (L := L.toCuts) ⟨_, o, X.avoid a⟩
  rw [commute_iff_eq, Cuts.only, ← (L.off_cut Z).left_mul f, ← f.left_mul (L.off_cut Z), (o.commute (L.on_cut Z) ((X.avoid a).mono_right le_sup_left)).eq]⟩

variable {X}

theorem Central.symbol (h : X.Central Φ) (s : Symbol K τ.sites) (a y) : Commute Φ (s.act L.toJets (X.copy a) y) :=
  .sum_right _ _ _ fun k _ => (h.left a ((s.on_coeff k).perm _)).mul_right (Jets.commute_fine (fun _ => h.mul) y (s.fn k))

theorem Central.twist (h : X.Central Φ) (l : ∀ x ∈ N, Φ x ∈ N') (m : x ∈ X.twist N c) : Φ x ∈ X.twist N' c := by
  refine X.twist_le (M := fun c => (X.twist N' c).comap (Φ.restrictScalars _)) (fun x m => X.twist_zero.ge ⟨l x m.1, X.mem_solutions.2 fun a b => ?_⟩)
    (fun a b c x m => ?_) c m
  · exact congr($((h.symbol ..).eq) x).symm.trans ((congrArg Φ (X.mem_solutions.1 m.2 a b)).trans Φ.map_zero)
  · exact Set.mem_of_eq_of_mem (s := X.twist N' _) congr($((h.symbol ..).eq) x) (X.pencil_mem a b m)

variable [Fintype I] (X)

theorem isFair_cocycle_weight (t) : IsNefApproximable (X.cocycle t) (X.weight t) := .prod fun _ _ => .prod fun _ _ => Character.isFair_character _ _

theorem Central.lat [IsFoliation P Γ H] {X : τ.Setup L I} (h : X.Central Φ) (r : L.Raises Φ k θ) (w : IsNearWeight ρ) (m : x ∈ X.lat j ρ c) :
    Φ x ∈ X.lat (j * k) (ρ * θ) c := h.twist (fun _ m => by rw [mul_right_comm j, mul_right_comm ρ]; exact r.lat (w.mul (X.isFair_cocycle_weight _).near) m) m

end Twist.Setup

variable [Fintype I]

structure Twist.Over (τ : Twist K) (L : Label K P Γ H) (I : Type) [Fintype I] where
  regular : τ.Regular
  map : Map P Γ H (Pt I (I × Fin 2)) (ProductGroup I (I × Fin 2)) (Tr I (I × Fin 2))
  copy : I → Perm Site
  apart : Pairwise fun a b => Disjoint (copy a '' τ.sites) (copy b '' τ.sites)
  avoid (a) : Disjoint (copy a '' τ.sites) L.allSites

namespace Twist.Over

variable (X : τ.Over L I)

@[reducible] def setup : τ.Setup L I :=
  { X with y a b := let u := Character.y (A := I) (a, b)
      ⟨fun z => (X.map.leaf z).y (a, b), u.hom.comp X.map.hom, u.isFn.comp X.map.isFn, fun _ _ => by rw [X.map.leaf_smul]; rfl⟩ }

variable [IsLamination P Γ H]

def gen : Gen (Tr I (I × Fin 2)) (polar I (I × Fin 2)) ⊕ I × Fin 2 → L.End
  | .inl c => (X.map.sect c.sect).scalar L.toCuts 1
  | .inr e => X.setup.pencil e.1 e.2

theorem exists_act : ∃ φ : (weights I).S →+* L.End, ∀ c, φ (.X c) = X.gen c :=
  exists_eval ((L.fineHom (1 : Character P Γ).isFn).comp ((algebraMap Cl _).comp (algebraMap ℚ Cl))) fun
    | .inl _, .inl _ => Sect.commute _ _ one_pos one_pos
    | .inl _, .inr _ => (X.setup.central_scalar _ one_pos).symbol ..
    | .inr _, .inl _ => ((X.setup.central_scalar _ one_pos).symbol ..).symm
    | .inr _, .inr _ => (X.regular X.setup).commute ..

@[irreducible] def act : (weights I).S →+* L.End := X.exists_act.choose

@[simp] theorem act_X (c) : X.act (.X c) = X.gen c := by unfold act; exact X.exists_act.choose_spec c

theorem commute_act (h : X.setup.Central Φ) (k : ∀ s : Sect P Γ H, Commute Φ (s.scalar L.toCuts 1)) (s) : Commute Φ (X.act s) := by
  induction s using MvPolynomial.induction_on with
  | C q => exact (commute_rat (X.act.comp MvPolynomial.C) q Φ).symm
  | add _ _ a b => exact map_add X.act .. ▸ a.add_right b
  | mul_X _ c a => rw [map_mul, act_X]; cases c; exacts [a.mul_right (k _), a.mul_right (h.symbol ..)]

theorem only_act (u : L.only .univ x = x) (s) : L.only .univ (X.act s x) = X.act s x := by
  lamination_instances P Γ H
  exact congr($((X.commute_act (X.setup.central_only _) (fun s => ((s.isScalar one_pos).commute_only .univ).symm) s).eq) x).trans (congrArg _ u)

theorem act_rep {s : (weights I).S} {t} (h : Rep s t) (u : L.only .univ x = x) : X.act s x = (X.map.sect t).scalar L.toCuts 1 x := by
  induction h generalizing x with
  | gen c => rw [act_X]; rfl
  | one h l => rw [map_one]; exact (congr($(Sect.scalar_one (L := L.toCuts) (X.map.isVertical h) (fun _ _ => l ..) one_pos) x).trans u).symm
  | @mul _ _ s t _ _ a b =>
    rw [map_mul, Module.End.mul_apply, a (X.only_act u _), b u]; exact congr($((X.map.sect s).scalar_mul (X.map.sect t) one_pos) x).symm

variable (j ρ) in
def obj (μ : (weights I).Λ) : Submodule (UnitBallSubring₆ K) L.Fun :=
  X.setup.lat (j * (X.map.line μ.1).cocycle 1) (ρ * (X.map.line μ.1).weight 1) (Finsupp.equivFunOnFinite.symm fun a => (μ.2 a).toNat)

theorem obj_line (μ : (weights I).Λ) (ν) (n : ℕ) : X.obj j ρ (μ + n • (ν, 0)) = X.setup.lat (j * (X.map.line μ.1).cocycle 1 * (X.map.line ν.1).cocycle 1 ^ n)
    (ρ * (X.map.line μ.1).weight 1 * (X.map.line ν.1).weight 1 ^ n) (Finsupp.equivFunOnFinite.symm fun a => (μ.2 a).toNat) := by
  have (ν : Line P Γ H) : (n • ν).cocycle (σ := σ) 1 = ν.cocycle 1 ^ n ∧ (n • ν).weight (σ := σ) 1 = ν.weight 1 ^ n := by
    induction n <;> simp [succ_nsmul, pow_succ, Line.add_cocycle, Line.add_weight, *]
  simp [obj, Line.add_cocycle, Line.add_weight, this, mul_assoc]

theorem obj_pencil {μ : (weights I).Λ} (h : 0 ≤ μ.2) (a) (n : ℕ) : X.obj j ρ (μ + n • .pencil a) = X.setup.lat (j * (X.map.line μ.1).cocycle 1)
    (ρ * (X.map.line μ.1).weight 1) ((Finsupp.equivFunOnFinite.symm fun a => (μ.2 a).toNat) + .single a n) := by
  classical
  simp only [obj, Prod.fst_add, Prod.smul_fst, LinePencilWeight.pencil_fst, smul_zero, add_zero]; congr 1; ext b
  have : 0 ≤ μ.2 b := h b
  by_cases e : a = b <;> simp [e]; omega

theorem only_obj {μ} (m : x ∈ X.obj j ρ μ) : L.only .univ x = x :=
  X.setup.twist_le (M := fun _ => LinearMap.eqLocus ((L.only .univ).restrictScalars (UnitBallSubring₆ K)) 1) (fun _ m => by exact m.1.2.choose_spec.2.only_univ)
    (fun a b _ _ m => by have := X.only_act m (.X (.inr (a, b))); rwa [act_X] at this) _ m

theorem monomial_mem (w : IsNearWeight ρ) {ν : (weights I).Λ} {s} (h : IsMonomial ν s) {μ : (weights I).Λ} (p : 0 ≤ μ.2) (m : x ∈ X.obj j ρ μ) :
    0 ≤ (μ + ν).2 ∧ X.act s x ∈ X.obj j ρ (μ + ν) := by
  induction h generalizing μ x with
  | @rep _ s h =>
    refine ⟨by simpa, ?_⟩
    rw [← one_nsmul (Prod.mk ..), obj_line, pow_one, pow_one, X.act_rep h (X.only_obj m)]
    exact (X.setup.central_scalar _ one_pos).lat ((X.map.sect s).raises L one_pos) (w.mul (Line.isMetric ..).1.near) m
  | pencil a b =>
    refine ⟨add_nonneg p (by classical simp), ?_⟩
    rw [← one_nsmul (LinePencilWeight.pencil a), X.obj_pencil p, act_X, add_comm]; exact X.setup.pencil_mem a b m
  | @mul ν _ _ _ _ _ a b => rw [add_comm ν, ← add_assoc, map_mul]; exact a (b p m).1 (b p m).2

@[reducible] def pieces (g : IsGood p j ρ) : Pieces (M := weights I) ((restrictScalarsIntegral K _).comp X.act) where
  obj a := X.obj j ρ a
  act_mem {a b _ x} k m := by
    change X.act _ x ∈ _
    induction k using Submodule.span_induction with
    | mem _ h => simpa only [add_sub_cancel] using (X.monomial_mem g.near h a.2.2 m).2
    | zero => simp
    | add _ _ _ _ a b => simpa using add_mem a b
    | smul q s _ h =>
      have e : X.act.comp MvPolynomial.C = (L.fineHom (1 : Character P Γ).isFn).comp ((algebraMap Cl _).comp (algebraMap ℚ Cl)) := Subsingleton.elim ..
      rw [← MvPolynomial.C_mul', map_mul, Module.End.mul_apply]
      rw [show X.act (.C q) = L.fineMul (1 : Character P Γ) fun _ => (q : Cl) from congr($e q), Jets.fine_const]
      refine Submodule.smul_mem (X.obj j ρ b) ⟨op _, ?_⟩ h
      exact mem_unitBallSubring_iff.2 (by simpa [scalarOp_const, Algebra.smul_def] using Bop.norm_smul_le (q : Cl) (1 : Bop K))

theorem exact_obj (g : IsGood p j ρ) (a : (weights I).nef) {μ : (weights I).Λ} {n} {s : Fin n → (weights I).S} (h : IsNet μ s) :
    KosExact (fun c => X.act (s c)) fun S => X.obj j ρ (a + S.card • μ) := by
  replace g := g.mul ((X.map.nef a.2.1).isFair_of_nef 1)
  induction h with
  | pencil i =>
    rw [funext fun S : Finset (Fin 2) => X.obj_pencil (j := j) (ρ := ρ) a.2.2 i S.card, funext fun k => X.act_X (.inr (i, k))]
    exact (X.regular X.setup).pencil i _ g
  | @sectionSystem W t s r =>
    have e {x : Finset (Fin W.m) → L.Fun} (m : ∀ S, x S ∈ X.obj j ρ (a + S.card • ((⟨_, t⟩, 0) : (weights I).Λ))) :
        kos (fun c => X.act (s c)) x = kos (fun c => ((X.map.sectionSystem W).sect c).scalar L.toCuts 1) x :=
      funext fun S => by simp only [kos, fun c S => X.act_rep (r c) (X.only_obj (m S))]
    intro x m z
    have k := (X.regular X.setup).sectionSystem (X.map.sectionSystem W) (Finsupp.equivFunOnFinite.symm fun b => (a.1.2 b).toNat) g
    rw [← funext fun S : Finset (Fin W.m) => X.obj_line (j := j) (ρ := ρ) a ⟨_, t⟩ S.card] at k
    exact (k x m ((e m).symm.trans z)).imp fun y k => ⟨k.1, (e k.1).trans k.2⟩

theorem exact (g : IsGood p j ρ) : (X.pieces g).Exact := fun a _ _ _ h => by
  simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul]; exact X.exact_obj g a h

end Twist.Over
end SteinbergRankThree.Bundles
