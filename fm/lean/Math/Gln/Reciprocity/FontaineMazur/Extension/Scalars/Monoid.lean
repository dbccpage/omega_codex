import Gln.Reciprocity.FontaineMazur.Extension.Scalars.CompletedFractions
import Gln.Reciprocity.FontaineMazur.Ground.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.BoundedLatticeVolumes

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Scalars

variable {Λ : DepthSpace} (G : Ground Λ)

theorem isShift_lat {E F : Bundle Λ} (e : Embedding E F) : IsShift e.lat := ⟨map_inf e.lat, by simp⟩

theorem isShift_left (Z : G.Lat) : IsShift (G.tensor.lat · Z) := ⟨(G.tensor.inf_lat · · Z), by simp⟩

theorem isShift_right (Y : G.Lat) : IsShift (G.tensor.lat Y) := ⟨G.tensor.lat_inf Y, by simp⟩

theorem exists_swap : ∃ h, ∀ Y Z, (G.rename h).lat (G.tensor.lat Y Z) = G.tensor.lat Z Y :=
  ⟨IndexRelabelling.join IndexRelabelling.odd IndexRelabelling.even fun m n => by simp; omega, G.lat_comm (by simp) (by simp)⟩

open IndexRelabelling in
theorem exists_assoc : ∃ h, ∀ X Y Z,
    (G.rename h).lat (G.tensor.lat (G.tensor.lat X Y) Z) = G.tensor.lat X (G.tensor.lat Y Z) :=
  ⟨join (join even (even.trans odd) fun m n => by simp; omega) (odd.trans odd) fun m n => by
      rw [join_apply]; split_ifs <;> simp <;> omega,
    G.lat_assoc (by ext; simp) (by ext; simp) (by simp)⟩

def scalarSet : Sublattice G.Lat where
  carrier := {Y | ∀ f, (G.rename f).lat Y = Y}
  supClosed' _ h _ k f := by rw [map_sup, h f, k f]
  infClosed' _ h _ k f := by rw [map_inf, h f, k f]

abbrev Scalar : Type := scalarSet G

variable {G}

@[simp] theorem rename_scalar (a : Scalar G) (f) : (G.rename f).lat a = a := a.2 f

theorem rename_lat_eq (a b : Scalar G) {h k : ℕ ↪ ℕ} (H : ∀ n, ∃ m, m % 2 = n % 2 ∧ h m = k n) :
    (G.rename k).lat (G.tensor.lat a b) = (G.rename h).lat (G.tensor.lat a b) := by
  choose u par eq using H
  have inj : Function.Injective u := fun m n e => k.injective (by rw [← eq, ← eq, e])
  have half (r : ℕ) : ∃ f : ℕ ↪ ℕ, ∀ n, u (2 * n + r) = 2 * f n + r % 2 := by
    have e (n) : u (2 * n + r) = 2 * (u (2 * n + r) / 2) + r % 2 := by have := par (2 * n + r); omega
    refine ⟨⟨fun n => u (2 * n + r) / 2, fun m n same => ?_⟩, e⟩
    have := inj (show u (2 * m + r) = u (2 * n + r) by rw [e m, e n]; simp only [] at same; rw [same])
    omega
  obtain ⟨f, hf⟩ := half 0
  obtain ⟨g, hg⟩ := half 1
  rw [← show Function.Embedding.trans ⟨u, inj⟩ h = k from DFunLike.ext _ _ eq, ← G.rename_rename_lat,
    G.lat_natural (f := f) (g := g) (DFunLike.ext _ _ hf) (DFunLike.ext _ _ hg), rename_scalar, rename_scalar]

theorem lat_mem (a b : Scalar G) : G.tensor.lat a b ∈ scalarSet G := fun h => by
  obtain ⟨φ, mono, hφ⟩ := Filter.extraction_forall_of_frequently
    (P := fun n k => ∃ m, m % 2 = n % 2 ∧ (if n % 4 < 2 then h else .refl ℕ) m = k) fun n => by
      generalize (if n % 4 < 2 then h else .refl ℕ) = e
      have inj : Function.Injective fun j => e (2 * j + n) := fun i j same => by simpa using same
      exact inj.nat_tendsto_atTop.frequently (.of_forall fun j => ⟨_, by omega, rfl⟩)
  have key (r : ℕ) (hr : r = 0 ∨ r = 2) : (G.rename (if r < 2 then h else .refl ℕ)).lat (G.tensor.lat a b) =
      (G.rename ⟨φ, mono.injective⟩).lat (G.tensor.lat a b) := by
    let k : ℕ ↪ ℕ := ⟨fun n => φ (4 * (n / 2) + n % 2 + r), fun m n e => by have := mono.injective e; omega⟩
    refine (rename_lat_eq a b (k := k) fun n => ?_).symm.trans
      (rename_lat_eq a b fun n => ⟨4 * (n / 2) + n % 2 + r, by omega, rfl⟩)
    obtain ⟨m, par, eq⟩ := hφ (4 * (n / 2) + n % 2 + r)
    simp only [show (4 * (n / 2) + n % 2 + r) % 4 < 2 ↔ r < 2 by omega] at eq
    exact ⟨m, by omega, eq⟩
  simpa using (key 0 (.inl rfl)).trans (key 2 (.inr rfl)).symm

instance : MetricLattice (Scalar G) where
  val a := val a.1
  val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
  dist_eq a b := MetricLattice.dist_eq a.1 b.1

@[simp] theorem val_coe (a : Scalar G) : val (a : G.Lat) = val a := rfl

instance : Add (Scalar G) := ⟨fun a b => ⟨_, lat_mem a b⟩⟩

instance : Zero (Scalar G) := ⟨G.o, fun _ => Embedding.lat_o _⟩

theorem coe_add (a b : Scalar G) : (a + b).1 = G.tensor.lat a b := rfl

@[simp] theorem coe_zero : (0 : Scalar G).1 = G.o := rfl

@[simp] theorem o_lat (a : Scalar G) : G.tensor.lat G.o a = a := by rw [G.unit_lat, rename_scalar]

instance : AddCommMonoid (Scalar G) where
  add_assoc a b c := have ⟨h, e⟩ := exists_assoc G; Subtype.ext (((a + b + c).2 h).symm.trans (e ..))
  zero_add a := Subtype.ext (o_lat a)
  add_zero a := Subtype.ext ((G.lat_unit _).trans (a.2 _))
  add_comm a b := have ⟨h, e⟩ := exists_swap G; Subtype.ext (((a + b).2 h).symm.trans (e ..))
  nsmul := nsmulRec

instance : IsTwist (Scalar G) (Scalar G) where
  vadd_inf _ _ _ := Subtype.ext (G.tensor.lat_inf ..)
  inf_vadd _ _ _ := Subtype.ext (G.tensor.inf_lat ..)
  val_vadd a b := (G.tensor.val_lat a b).trans (by simp)

instance : IsOrderedAddMonoid (Scalar G) where
  add_le_add_left _ _ h c := (IsTwist.left c).mono h

theorem scalar_add_inf (a b c : Scalar G) : a + b ⊓ c = (a + b) ⊓ (a + c) := IsTwist.vadd_inf a b c

theorem scalar_add_sup (a b c : Scalar G) : a + b ⊔ c = (a + b) ⊔ (a + c) := IsTwist.vadd_sup a b c

variable (G) in
def ofDepth : Λ →+ Scalar G where
  toFun δ := ⟨δ +ᵥ G.o, fun _ => by simp⟩
  map_zero' := Subtype.ext (zero_vadd ..)
  map_add' δ η := Subtype.ext <| show _ = G.tensor.lat (δ +ᵥ G.o) (η +ᵥ G.o) by
    rw [Tensor.vadd_lat, Tensor.lat_vadd, Tensor.lat_o]; exact add_vadd ..

@[simp] theorem coe_ofDepth (δ : Λ) : (ofDepth G δ).1 = δ +ᵥ G.o := rfl

@[simp] theorem val_ofDepth (δ : Λ) : val (ofDepth G δ) = size δ := by
  rw [← val_coe, coe_ofDepth]; simp

theorem coe_ofDepth_add (δ : Λ) (a : Scalar G) : (ofDepth G δ + a).1 = δ +ᵥ a.1 := by simp [coe_add]

theorem ofDepth_add_add (δ η : Λ) (a : Scalar G) : ofDepth G δ + (ofDepth G η + a) = ofDepth G (δ + η) + a := by
  rw [map_add, add_assoc]

theorem inf_le_sup_nsmul (x e : Scalar G) (N : ℕ) : x ⊓ e ≤ x ⊓ 0 ⊔ (e + N • (x ⊓ 0)) := by
  have one (e : Scalar G) : x ⊓ e ≤ x ⊓ 0 ⊔ (e + x ⊓ 0) :=
    calc x ⊓ e ≤ (0 ⊔ e + x) ⊓ (0 ⊔ e + 0) := inf_le_inf (le_add_of_nonneg_left le_sup_left) (by simp)
      _ = _ := by rw [← scalar_add_inf, add_comm, scalar_add_sup, add_zero, add_comm]
  induction N with
  | zero => simpa using inf_le_right.trans le_sup_right
  | succ N ih =>
    refine (le_inf ih inf_le_left).trans ?_
    rw [sup_inf_assoc_of_le _ inf_le_left, succ_nsmul, ← add_assoc]
    exact sup_le le_sup_left ((inf_comm ..).trans_le (one _))

theorem nsmul_inf_zero_le (y : Scalar G) (N : ℕ) : ((N + 1) • y) ⊓ 0 ≤ y := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc _ ≤ (y ⊔ 0 + (N + 1) • y) ⊓ (y ⊔ 0 + 0) :=
          inf_le_inf (by rw [succ_nsmul']; exact add_le_add le_sup_left le_rfl) (by simp)
      _ ≤ y ⊔ 0 + y ⊓ 0 := by rw [← scalar_add_inf]; exact add_le_add le_rfl (le_inf ih inf_le_right)
      _ ≤ y := by
        rw [add_comm, scalar_add_sup]
        exact sup_le (add_le_of_nonpos_left inf_le_right) (by simp)

theorem exists_nsmul_eq {δ : Λ} (h : 0 ≤ δ) {r : ℝ} (pos : 0 < r) :
    ∃ (N : ℕ) (ε : Λ), 0 ≤ ε ∧ size ε < r ∧ (N + 1) • ε = δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (size δ / r)
  refine ⟨N, ((N : ℝ) + 1)⁻¹ • δ, smul_nonneg (by positivity) h, ?_, ?_⟩
  · rw [div_lt_iff₀ pos] at hN
    rw [size_smul, inv_mul_lt_iff₀ (by positivity)]; linarith
  · rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ, smul_inv_smul₀ (by positivity)]

theorem staircase (a : Scalar G) (N : ℕ) (p : Scalar G → Prop) (mono : ∀ {x y}, p y → x ≤ y → p x)
    (sup : ∀ {x y}, p x → p y → p (x ⊔ y)) (h : ∀ t, p (ofDepth G t + N • ((ofDepth G (-t) + a) ⊓ 0)))
    {r : ℝ} (pos : 0 < r) : ∃ x, p x ∧ val a - r < val x := by
  obtain ⟨δ, hδ⟩ := Bundle.Lat.exists_boundedBy a.1
  obtain ⟨K, ε, nonneg, small, eq⟩ := exists_nsmul_eq (add_nonneg hδ.1 hδ.1) pos
  have key (k : ℕ) : p ((ofDepth G (-ε) + a) ⊓ ofDepth G (-δ + k • ε)) := by
    induction k with
    | zero =>
      have : 0 ≤ ofDepth G δ + a := by
        rw [← Subtype.coe_le_coe, coe_ofDepth_add]; exact Bundle.Lat.neg_vadd_le_iff.1 hδ.ge
      exact mono (h (-δ)) (by simp [inf_eq_right.2 this])
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      generalize -δ + k • ε = s at ih ⊢
      refine mono (sup ih (h (s + ε))) ?_
      have := add_le_add (le_refl (ofDepth G s)) (inf_le_sup_nsmul (ofDepth G (-(s + ε)) + a) (ofDepth G ε) N)
      rwa [scalar_add_sup, scalar_add_inf, scalar_add_inf, ofDepth_add_add, ofDepth_add_add, add_zero,
        ← map_add, show s + -(s + ε) = -ε by abel] at this
  refine ⟨ofDepth G (-ε) + a, mono (key (K + 1)) (le_inf le_rfl ?_), ?_⟩
  · rw [eq, neg_add_cancel_left, ← Subtype.coe_le_coe, coe_ofDepth_add]
    exact (Bundle.Lat.neg_vadd_le nonneg _).trans hδ.le
  · rw [IsTwist.val_add, val_ofDepth, size_neg]; linarith

theorem exists_lat_eq {E F : Bundle Λ} (e : Embedding E F) {X : F.Lat}
    (h : ∀ r > 0, ∃ W, e.lat W ≤ X ∧ val X - r < val W) : ∃ W, e.lat W = X := by
  obtain ⟨δ, hδ⟩ := X.exists_boundedBy
  obtain ⟨W, mem, lub⟩ := Bundle.Lat.exists_isLUB_mem_closure (s := {W | e.lat W ≤ X})
    ((h 1 one_pos).imp fun _ h => h.1)
    ⟨δ +ᵥ E.o, fun W le => (isShift_lat e).le_iff.1 (by simpa using le_trans le hδ.le)⟩
    fun V hV W hW => ⟨V ⊔ W, (map_sup ..).trans_le (sup_le hV hW), le_sup_left, le_sup_right⟩
  refine ⟨W, eq_of_le_of_val_le
    ((isClosed_le (isShift_lat e).isometry.continuous continuous_const).closure_subset mem)
    (le_of_forall_pos_le_add fun r pos => ?_)⟩
  obtain ⟨V, le, lt⟩ := h r pos
  rw [e.val_lat]; linarith [val_mono (lub.1 le)]

theorem exists_twist (a : Scalar G) (Y : G.Lat) : ∃ W, (G.rename IndexRelabelling.even).lat W = G.tensor.lat Y a := by
  refine exists_lat_eq _ fun r pos => ?_
  obtain ⟨δ, hδ⟩ := Y.exists_boundedBy
  obtain ⟨N, ε, -, small, eq⟩ := exists_nsmul_eq (add_nonneg hδ.1 hδ.1) (half_pos pos)
  have mono {x y : Scalar G} (h : x ≤ y) : G.tensor.lat Y x ≤ G.tensor.lat Y y := (isShift_right G Y).mono h
  obtain ⟨x, ⟨W, ge, le⟩, lt⟩ := staircase (ofDepth G (-ε) + a) (N + 1)
    (fun x => ∃ W, G.tensor.lat Y x ≤ (G.rename IndexRelabelling.even).lat W ∧ (G.rename IndexRelabelling.even).lat W ≤ G.tensor.lat Y a)
    (fun ⟨W, ge, le⟩ h => ⟨W, (mono h).trans ge, le⟩)
    (fun ⟨V, h₁, h₂⟩ ⟨W, k₁, k₂⟩ => ⟨V ⊔ W, by
      rw [map_sup]; exact ⟨((isShift_right G Y).sup ..).trans_le (sup_le_sup h₁ k₁), sup_le h₂ k₂⟩⟩)
    (fun t => by
      set x := ofDepth G (-t) + (ofDepth G (-ε) + a) with hx
      set u := ofDepth G t + (N + 1) • (x ⊓ 0) with hu
      refine ⟨(t +ᵥ Y) ⊓ (δ +ᵥ u.1), ?_⟩
      have e : (G.rename IndexRelabelling.even).lat (t +ᵥ Y) = G.tensor.lat Y (ofDepth G t) := by simp [G.lat_unit]
      rw [map_inf, e, Embedding.lat_vadd, rename_scalar]
      refine ⟨le_inf (mono (add_le_of_nonpos_right (nsmul_nonpos inf_le_right _)))
        (by simpa using (isShift_left G u).mono hδ.le), ?_⟩
      have big : δ +ᵥ u.1 ≤ G.tensor.lat Y (ofDepth G (δ + δ) + u).1 := by
        refine le_trans ?_ ((isShift_left G _).mono hδ.ge)
        beta_reduce
        rw [Tensor.vadd_lat, o_lat, coe_ofDepth_add (δ + δ), vadd_vadd, neg_add_cancel_left]
      refine (inf_le_inf le_rfl big).trans ((G.tensor.lat_inf ..).symm.trans_le (mono (x := _ ⊓ _) ?_))
      calc _ = ofDepth G t + ((N + 1) • (ofDepth G ε + x ⊓ 0)) ⊓ 0 := by
            rw [scalar_add_inf (ofDepth G t), add_zero, nsmul_add, ← map_nsmul, eq, hu, add_left_comm, inf_comm]
        _ ≤ ofDepth G t + (ofDepth G ε + x) :=
            add_le_add le_rfl ((nsmul_inf_zero_le _ _).trans (add_le_add le_rfl inf_le_left))
        _ = a := by
            rw [hx, ofDepth_add_add, ofDepth_add_add, ofDepth_add_add, show t + ε + -t + -ε = 0 by abel,
              map_zero, zero_add]) (half_pos pos)
  refine ⟨W, le, ?_⟩
  have := val_mono ge
  simp [IsTwist.val_add] at this lt ⊢
  linarith

instance : VAdd (Scalar G) G.Lat := ⟨fun a Y => (exists_twist a Y).choose⟩

variable (a b : Scalar G) (Y Z : G.Lat)

theorem rename_even_vadd : (G.rename IndexRelabelling.even).lat (a +ᵥ Y) = G.tensor.lat Y a := (exists_twist a Y).choose_spec

theorem vadd_lat_o : G.tensor.lat (a +ᵥ Y) G.o = G.tensor.lat Y a := by rw [G.lat_unit, rename_even_vadd]

theorem eq_of_lat_o {Y Z : G.Lat} (h : G.tensor.lat Y G.o = G.tensor.lat Z G.o) : Y = Z :=
  (isShift_left G G.o).isometry.injective h

theorem vadd_scalar : a +ᵥ b.1 = (a + b).1 :=
  eq_of_lat_o (by rw [vadd_lat_o, G.lat_unit, rename_scalar, add_comm]; rfl)

@[simp] theorem vadd_o : a +ᵥ G.o = a.1 := by simpa using vadd_scalar a 0

@[simp] theorem ofDepth_vadd (δ : Λ) : ofDepth G δ +ᵥ Y = δ +ᵥ Y := eq_of_lat_o (by simp [vadd_lat_o])

class KeepsScalars (σ : Embedding G.toBundle G.toBundle) : Prop where
  lat_vadd : ∀ (a : Scalar G) (Y : G.Lat), σ.lat (a +ᵥ Y) = a +ᵥ σ.lat Y

theorem KeepsScalars.of_left {σ τ : Embedding G.toBundle G.toBundle}
    (h : ∀ Y Z, τ.lat (G.tensor.lat Y Z) = G.tensor.lat (σ.lat Y) Z) : KeepsScalars σ :=
  ⟨fun a Y => eq_of_lat_o (by rw [← h, vadd_lat_o, vadd_lat_o, h])⟩

open IndexRelabelling in
instance (f) : KeepsScalars (G.rename f) :=
  .of_left (τ := G.rename (join (f.trans even) odd fun m n => by simp; omega)) fun Y Z => by
    rw [G.lat_natural (f := f) (g := .refl ℕ) (by simp) (by ext; simp)]; simp

theorem lat_scalar_vadd : G.tensor.lat Y (a +ᵥ Z) = a +ᵥ G.tensor.lat Y Z := by
  obtain ⟨h, e⟩ := exists_assoc G
  refine eq_of_lat_o ((isShift_lat (G.rename h)).isometry.injective ?_)
  rw [vadd_lat_o, e, e, vadd_lat_o]

theorem scalar_vadd_lat : G.tensor.lat (a +ᵥ Y) Z = a +ᵥ G.tensor.lat Y Z := by
  obtain ⟨h, e⟩ := exists_swap G
  rw [← e, lat_scalar_vadd, KeepsScalars.lat_vadd, e]

instance : AddAction (Scalar G) G.Lat where
  zero_vadd Y := eq_of_lat_o (vadd_lat_o 0 Y)
  add_vadd a b Y := eq_of_lat_o <| by
    rw [vadd_lat_o, scalar_vadd_lat, vadd_lat_o, ← lat_scalar_vadd, vadd_scalar]

instance : IsTwist (Scalar G) G.Lat where
  vadd_inf _ _ _ := eq_of_lat_o (by simp only [vadd_lat_o, Tensor.inf_lat])
  inf_vadd _ _ _ := eq_of_lat_o (by simp only [vadd_lat_o, Tensor.inf_lat]; exact G.tensor.lat_inf ..)
  val_vadd a Y := by simpa [add_comm] using congrArg val (rename_even_vadd a Y)

theorem scalar_vadd_cut (S : G.Sub) : a +ᵥ S.cut Y Z = S.cut (a +ᵥ Y) (a +ᵥ Z) :=
  eq_of_lat_o (by simp only [vadd_lat_o, ← Tensor.cut_left])

theorem scalar_vadd_vol (S : G.Sub) : (a +ᵥ Y).vol S = Y.vol S + val a * val S := by
  refine G.dense_finDeg.induction (P := fun S => (a +ᵥ Y).vol S = Y.vol S + val a * val S) (fun S fin => ?_)
    (isClosed_eq (by fun_prop) (by fun_prop)) S
  have := G.tensor.lat_deg_inf Y a (S := S) fin .top
  rw [← vadd_lat_o, G.tensor.lat_deg_inf _ _ (S := S) fin .top] at this
  simp [Bundle.Lat.deg] at this
  linarith

end FontaineMazurTheory.Scalars
