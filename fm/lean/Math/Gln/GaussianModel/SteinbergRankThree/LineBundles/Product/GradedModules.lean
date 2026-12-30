import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.Main

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Lam Curves CategoryTheory Filter Function

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {M M' : Weights} {V V' : Type} [AddCommGroup V] [Module (UnitBallSubring₆ K) V] [AddCommGroup V']
  [Module (UnitBallSubring₆ K) V'] {φ : M.S →+* Module.End (UnitBallSubring₆ K) V} {φ' : M.S →+* Module.End (UnitBallSubring₆ K) V'} {a b : M.nef} {δ : M.Vert} {e : ℕ}

instance : Length (UnitBallSubring₆ K) := ⟨length, length_bot, fun f A => (add_comm ..).trans (length_map_add f A)⟩

variable (φ) in
@[ext] structure Pieces where
  obj : M.nef → Submodule (UnitBallSubring₆ K) V
  act_mem {a b : M.nef} {s x} : s ∈ M.sec (b - a) → x ∈ obj a → φ s x ∈ obj b

namespace Pieces

variable (A B : Pieces φ)

@[reducible] def mod : NefGradedModule M (UnitBallSubring₆ K) := .of φ A.obj A.act_mem

theorem mod_act {s} (m : s ∈ M.sec (b - a)) (x : A.obj a) : A.mod.act a b s x = ⟨φ s x, A.act_mem m x.2⟩ := Subtype.ext (NefGradedModule.of_act _ _ _ m x)

@[reducible] def shift (c : M.nef) : Pieces φ := ⟨fun a => A.obj (c + a), fun m => A.act_mem (by simpa using m)⟩
@[reducible] def comap (f : M'.Hom M) : Pieces (φ.comp f.ring) := ⟨fun a => A.obj (f.up a), fun m => A.act_mem (f.sec_sub m)⟩

def Intertwines (φ' : M.S →+* Module.End (UnitBallSubring₆ K) V') (f : V →ₗ[UnitBallSubring₆ K] V') : Prop := ∀ ⦃a x⦄, x ∈ A.obj a → ∀ s, f (φ s x) = φ' s (f x)

@[reducible] def map {f : V →ₗ[UnitBallSubring₆ K] V'} (h : A.Intertwines φ' f) : Pieces φ' :=
  ⟨fun a => (A.obj a).map f, fun m ⟨_, k, e⟩ => ⟨_, A.act_mem m k, e ▸ h k _⟩⟩

def Exact : Prop := ∀ (a μ : M.nef) {n} (s : Fin n → M.S), M.IsNet μ s → KosExact (fun c => φ (s c)) fun S => A.obj (a + S.card • μ)

structure Near : Prop where
  finite (a : M.nef) : relLength (A.obj a) (B.obj a) ≠ ⊤
  grows {c : AddSubmonoid M.Λ} (a μ : M.nef) : c ∈ M.cones → μ.1 ∈ c → ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, rlen (A.obj (a + k • μ)) (B.obj (a + k • μ)) ≤ C * k ^ 4

structure Flat : Prop where
  exact : A.Exact
  near {a b : M.nef} {δ : M.Vert} : 0 ≤ δ → b - a = M.wt δ → (A.shift b).Near (A.shift a)

theorem mono (p : 0 ≤ δ) (w : b - a = M.wt δ) : A.obj a ≤ A.obj b := fun _ m => 
  Set.mem_of_eq_of_mem (s := A.obj b) congr($φ.map_one _).symm (A.act_mem (w ▸ M.one_mem_wt p) m)

theorem koszul_mod {μ : M.nef} {n} {s : Fin n → M.S} (h : M.IsNet μ s) (a x S) : (A.mod.koszul a μ s x S).1 = kos (fun c => φ (s c)) (x · |>.1) S := by
  simp only [NefGradedModule.koszul, kos, LinearMap.pi_apply, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun c m => congrArg (_ • ·) (NefGradedModule.of_act _ _ _ ?_ _)
  simpa [← Finset.card_erase_add_one m, succ_nsmul] using M.net_mem h c

variable {A B} {C : Pieces φ} {A' B' : Pieces φ'} {P Q N : NefGradedModule M (UnitBallSubring₆ K)}

theorem Exact.shift (h : A.Exact) (c) : (A.shift c).Exact := fun a μ _ s n => by simpa only [add_assoc] using h (c + a) μ s n

theorem Exact.map (h : A.Exact) {f} (i : A.Intertwines φ' f) (k : ∀ a, ∀ x ∈ A.obj a, f x = 0 → x = 0) : (A.map i).Exact := fun a μ _ s n y m z => by
  have e {x} (m : ∀ S : Finset _, x S ∈ A.obj (a + S.card • μ)) S : f (kos (fun c => φ (s c)) x S) = kos (fun c => φ' (s c)) (fun S => f (x S)) S := by
    simp only [kos, map_sum, map_zsmul, i (m _)]
  choose x m r using m
  obtain rfl := funext r
  obtain ⟨v, l, rfl⟩ := h a μ s n x m <| funext fun S =>
    k _ _ (A.koszul_mod n a (fun S => ⟨_, m S⟩) S ▸ Subtype.prop _) ((e m S).trans (congrFun z S))
  exact ⟨_, fun S => ⟨_, l S, rfl⟩, funext fun S => (e l S).symm⟩

def Presents (P : NefGradedModule M (UnitBallSubring₆ K)) (A B : Pieces φ) : Prop := ∃ π : ∀ a, A.obj a →ₗ[UnitBallSubring₆ K] P.obj a, (∀ a, Surjective (π a)) ∧
  (∀ a x, π a x = 0 ↔ x.1 ∈ B.obj a) ∧ ∀ {a b : M.nef} {s} (m : s ∈ M.sec (b - a)) x, P.act a b s (π a x) = π b ⟨φ s x, A.act_mem m x.2⟩

variable (A B) in
def modulo : NefGradedModule M (UnitBallSubring₆ K) := NefGradedModule.Sub.quot (P := A.mod) ⟨fun a => (B.obj a).comap (A.obj a).subtype, fun m k => by rw [A.mod_act m]; exact B.act_mem m k⟩

variable (A B) in
theorem presents_modulo : Presents (A.modulo B) A B := ⟨fun _ => Submodule.mkQ _, fun _ => Submodule.mkQ_surjective _,
  fun _ _ => Submodule.Quotient.mk_eq_zero _, fun m x => (NefGradedModule.Sub.quot_act _ m _).trans (congrArg _ (A.mod_act m x))⟩

variable (A) in
theorem presents_quot (p : 0 ≤ δ) (w : b - a = M.wt δ) : Presents (A.mod.quot a b) (A.shift b) (A.shift a) := by
  have o : 1 ∈ M.sec (b - a) := w ▸ M.one_mem_wt p
  refine ⟨fun c => ((A.mod.lower a b).obj c).mkQ, fun _ => Submodule.mkQ_surjective _, fun c x => (Submodule.Quotient.mk_eq_zero _).trans ?_,
    fun m x => (NefGradedModule.Sub.quot_act _ m _).trans (congrArg _ (A.mod_act (by simpa using m) x))⟩
  have e := A.mod_act (a := a + c) (b := b + c) (s := 1) (by simpa)
  simp only [NefGradedModule.lower, iSup_pos o, LinearMap.mem_range]
  exact (exists_congr fun y => by rw [e y]).trans (by simp [Subtype.ext_iff])

namespace Presents

theorem comap (h : Presents P A B) (f : M'.Hom M) : Presents (P.comap f) (A.comap f) (B.comap f) :=
  let ⟨π, s, z, c⟩ := h; ⟨fun _ => π _, fun _ => s _, fun _ => z _, fun m => c (f.sec_sub m)⟩

theorem pull (h : Presents P A' B') {f} (i : A.Intertwines φ' f) (u : ∀ a, (A.obj a).map f ⊔ B'.obj a = A'.obj a)
    (k : ∀ a, A.obj a ⊓ (B'.obj a).comap f = B.obj a) : Presents P A B := by
  obtain ⟨π, s, z, c⟩ := h
  have l a x (m : x ∈ A.obj a) : f x ∈ A'.obj a := u a ▸ Submodule.mem_sup_left ⟨x, m, rfl⟩
  refine ⟨fun a => π a ∘ₗ f.restrict (l a), fun a => (s a).forall.2 fun y => ?_, fun a x => by simp [z, ← k a],
    fun m x => (c m _).trans (congrArg _ (Subtype.ext (i x.2 _).symm))⟩
  obtain ⟨_, ⟨x, m, rfl⟩, v, n, e⟩ := Submodule.mem_sup.1 ((u a).ge y.2)
  exact ⟨⟨x, m⟩, by rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, z]; simpa [← e]⟩

theorem length_eq (h : Presents P A B) (a) : P.length a = relLength (A.obj a) (B.obj a) := by
  obtain ⟨π, s, z, -⟩ := h
  have := relLength_map (A.obj a).subtype ⊤ (B.obj a)
  rw [Submodule.map_subtype_top, show (B.obj a).comap (A.obj a).subtype = LinearMap.ker (π a) from Submodule.ext fun x => (z a x).symm, relLength_ker,
    Submodule.map_top, LinearMap.range_eq_top.2 (s a)] at this
  exact this.symm

theorem grows (h : Presents P A B) (n : A.Near B) {c} (m : c ∈ M.cones) : P.Grows c 4 := fun a μ k => (n.grows a μ m k).imp fun _ l =>
  l.frequently.mono fun _ l => by rw [h.length_eq, ← ENNReal.ofReal_toReal (n.finite _)]; exact ENNReal.ofReal_le_ofReal l

theorem good (h : Presents P A B) (x : A.Exact) (y : B.Exact) (l : B.obj ≤ A.obj) (n : A.Near B)
    (d : ∃ k : ℕ, ∀ a b : M.nef, b - a = M.wt (k • M.unit) → A.obj a ≤ B.obj b) : P.Good := by
  have ⟨π, o, z, c⟩ := h
  refine ⟨fun a μ _ s k => relLength_of_le fun v m => ?_, fun a => h.length_eq a ▸ n.finite a, d.imp fun k d a b w => ?_, h.grows n⟩
  · have e x S : P.koszul a μ s (fun S => π _ (x S)) S = π _ (A.mod.koszul a μ s x S) := by
      simp only [NefGradedModule.koszul, LinearMap.pi_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_zsmul]
      refine Finset.sum_congr rfl fun i m => congrArg _ ?_
      have : s i ∈ M.sec ((a + S.card • μ : M.nef) - (a + (S.erase i).card • μ : M.nef)) := by
        simpa [← Finset.card_erase_add_one m, succ_nsmul] using M.net_mem k i
      exact (c this _).trans (congrArg _ (A.mod_act this _).symm)
    choose u r using fun S => o _ (v S)
    obtain rfl := funext r
    obtain ⟨t, p, q⟩ := (x a μ s k).quot (y a μ s k) (fun _ _ m => l _ m) (fun _ _ => (Commute.all ..).map φ) (fun S => (u S).2) fun S => by
      rw [← A.koszul_mod k, ← z, ← e]; exact congrFun m S
    refine ⟨fun S => π _ ⟨_, p S⟩, funext fun S => ?_⟩
    rw [e, eq_comm, ← sub_eq_zero, ← map_sub, z, Submodule.coe_sub, A.koszul_mod k]; exact q S
  · exact LinearMap.ext <| (o a).forall.2 fun x =>
      (c (w ▸ M.one_mem_wt (nsmul_nonneg M.unit_nonneg k)) x).trans ((z ..).2 (by simpa using d a b w x.2))

private theorem exists_hom {π : ∀ a, A.obj a →ₗ[UnitBallSubring₆ K] P.obj a} {π' : ∀ a, B.obj a →ₗ[UnitBallSubring₆ K] Q.obj a} (o : ∀ a, Surjective (π a)) (l : A.obj ≤ B.obj)
    (c : ∀ {a b : M.nef} {s} (m : s ∈ M.sec (b - a)) x, P.act a b s (π a x) = π b ⟨φ s x, A.act_mem m x.2⟩)
    (c' : ∀ {a b : M.nef} {s} (m : s ∈ M.sec (b - a)) x, Q.act a b s (π' a x) = π' b ⟨φ s x, B.act_mem m x.2⟩)
    (z : ∀ a x, π a x = 0 → π' a ⟨x, l a x.2⟩ = 0) : ∃ u : P ⟶ Q, ∀ a x, u.app a (π a x) = π' a ⟨x, l a x.2⟩ := by
  have (a : M.nef) : ∃ u : P.obj a →ₗ[UnitBallSubring₆ K] Q.obj a, ∀ x, u (π a x) = π' a ⟨x, l a x.2⟩ :=
    ⟨(LinearMap.ker (π a)).liftQ (π' a ∘ₗ Submodule.inclusion (l a)) (z a) ∘ₗ ((π a).quotKerEquivOfSurjective (o a)).symm.toLinearMap, fun _ => by simp; rfl⟩
  choose u e using this
  exact ⟨⟨u, fun m => (o _).forall.2 fun x => by rw [c m, e, e, c' m]⟩, e⟩

theorem size_add (p : Presents P B C) (q : Presents Q A C) (n : Presents N A B) (k : C.obj ≤ B.obj) (l : B.obj ≤ A.obj) (ρ : State M (UnitBallSubring₆ K) e)
    (gp : P.Good) (gq : Q.Good) (gn : N.Good) : ρ.size Q = ρ.size P + ρ.size N := by
  obtain ⟨p, sp, zp, cp⟩ := p
  obtain ⟨q, sq, zq, cq⟩ := q
  obtain ⟨n, sn, zn, cn⟩ := n
  obtain ⟨u, eu⟩ := exists_hom sp l cp cq (by simp [zp, zq])
  obtain ⟨v, ev⟩ := exists_hom sq le_rfl cq cn fun a x h => (zn ..).2 (k a ((zq ..).1 h))
  refine (ρ.shortExact gp gq gn (u := u) (v := v) (fun a => (injective_iff_map_eq_zero _).2 ((sp a).forall.2 (by simp [eu, zp, zq])))
    (fun a y => ⟨fun h => ?_, ?_⟩) fun a => (sn a).forall.2 fun x => ⟨_, ev a x⟩).2.2
  · obtain ⟨x, rfl⟩ := sq a y
    exact ⟨_, eu a ⟨x, (zn ..).1 ((ev ..).symm.trans h)⟩⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := sp a y
    simp [eu, ev, zn]

theorem exists_retract (p : Presents P A B) (q : Presents Q A B) : ∃ (u : P ⟶ Q) (v : Q ⟶ P), u ≫ v = 𝟙 P := by
  obtain ⟨p, sp, zp, cp⟩ := p
  obtain ⟨q, sq, zq, cq⟩ := q
  obtain ⟨u, eu⟩ := exists_hom sp le_rfl cp cq (by simp [zp, zq])
  obtain ⟨v, ev⟩ := exists_hom sq le_rfl cq cp (by simp [zp, zq])
  exact ⟨u, v, NefGradedModule.hom_ext fun a => (sp a).forall.2 fun x => by simp [eu, ev]⟩

theorem good_of (p : Presents P A B) (q : Presents Q A B) (g : Q.Good) : P.Good := let ⟨u, v, e⟩ := p.exists_retract q; g.of_retract u v e

theorem size_eq (p : Presents P A B) (q : Presents Q A B) (g : Q.Good) (ρ : State M (UnitBallSubring₆ K) e) : ρ.size P = ρ.size Q := by
  have {P Q} (p : Presents P A B) (q : Presents Q A B) (g : Q.Good) : ρ.size P ≤ ρ.size Q := by
    obtain ⟨u, v, e⟩ := p.exists_retract q
    have h := p.good_of q g
    exact (congrArg ρ.rk e).ge.trans ((ρ.comp_le_right h g h u v).trans (ρ.comp_le_left g g h (𝟙 Q) v))
  exact (this p q g).antisymm (this q p (p.good_of q g))

theorem of_map (h : Presents P A' B') {f} (i : A.Intertwines φ' f) (k : ∀ a, ∀ x ∈ A.obj a, f x = 0 → x = 0) (l : B.obj ≤ A.obj)
    (u : ∀ a, (A.obj a).map f = A'.obj a) (v : ∀ a, (B.obj a).map f = B'.obj a) : Presents P A B :=
  h.pull i (fun a => by rw [← u, ← v, sup_eq_left]; exact Submodule.map_mono (l a)) fun a => v a ▸ le_antisymm
    (fun x ⟨m, y, n, e⟩ => sub_eq_zero.1 (k a _ (sub_mem (l a n) m) (by simp [e])) ▸ n) (le_inf (l a) (Submodule.le_comap_map ..))

end Presents

theorem length_quot (p : 0 ≤ δ) (w : b - a = M.wt δ) (c) : (A.mod.quot a b).length c = relLength (A.obj (b + c)) (A.obj (a + c)) :=
  (A.presents_quot p w).length_eq c

theorem _root_.SteinbergRankThree.Bundles.start_size (P : NefGradedModule M (UnitBallSubring₆ K)) : (State.start M (UnitBallSubring₆ K)).size P = (P.length 0).toReal := by
  rw [Rank.size, State.start_rk, NefGradedModule.id_app, LinearMap.range_id]; rfl

theorem start_quot (p : 0 ≤ δ) (w : b - a = M.wt δ) : (State.start M (UnitBallSubring₆ K)).size (A.mod.quot a b) = rlen (A.obj b) (A.obj a) := by
  rw [start_size, length_quot p w, add_zero, add_zero]; rfl

theorem Flat.mod (h : A.Flat) : A.mod.Flat where
  exact a μ _ s n x m := by
    obtain ⟨y, k, e⟩ := h.exact a μ s n _ (fun S => (x S).2) (funext fun S => (A.koszul_mod n a x S).symm.trans congr(($m S).1))
    exact ⟨fun S => ⟨_, k S⟩, funext fun S => Subtype.ext ((A.koszul_mod n ..).trans (congrFun e S))⟩
  injective p w x y e := by
    rw [A.mod_act (w ▸ M.one_mem_wt p), A.mod_act (w ▸ M.one_mem_wt p)] at e; simpa using e
  finite p w := A.length_quot p w 0 ▸ (h.near p w).finite 0
  grows p w := (A.presents_quot p w).grows (h.near p w)

theorem Flat.map (h : A.Flat) {f} (i : A.Intertwines φ' f) (k : ∀ a, ∀ x ∈ A.obj a, f x = 0 → x = 0) : (A.map i).Flat := by
  have l (X Y : Submodule _ V) : relLength (X.map f) (Y.map f) ≤ relLength X Y := by rw [relLength_map]; gcongr; exact Submodule.le_comap_map ..
  exact ⟨h.exact.map i k, fun p w => have n := h.near p w; ⟨fun c => ne_top_of_le_ne_top (n.finite c) (l ..), fun c μ m o =>
    (n.grows c μ m o).imp fun _ e => e.mono fun _ => (ENNReal.toReal_mono (n.finite _) (l ..)).trans⟩⟩

theorem Flat.size_map (h : A.Flat) {f} (i : A.Intertwines φ' f) (k : ∀ a, ∀ x ∈ A.obj a, f x = 0 → x = 0) (ρ : State M (UnitBallSubring₆ K) e) (p : 0 ≤ δ)
    (w : b - a = M.wt δ) : ρ.size ((A.map i).mod.quot a b) = ρ.size (A.mod.quot a b) :=
  (((A.map i).presents_quot p w).of_map (A := A.shift b) (B := A.shift a) (fun _ => @i _) (fun _ => k _) (fun _ => A.mono p (by simpa))
    (fun _ => rfl) fun _ => rfl).size_eq (A.presents_quot p w) (h.mod.good p w) ρ

end Pieces
end SteinbergRankThree.Bundles
