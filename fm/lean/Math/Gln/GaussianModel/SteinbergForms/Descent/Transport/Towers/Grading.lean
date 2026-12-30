import Gln.GaussianModel.SteinbergForms.Descent.Transport.Towers.FilteredComplexes

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Lin.Sub Cx SteinbergRankThree.Picard.Slices Triangles Finset Real

variable {Ω : Lin} {J : Type} [Preorder J] {P P₀ : J → Class Ω} {X Y : Cx Ω (J × ℕ)} {A E Q : Cx Ω J} {B C : Ω.Sub Unit}

variable (E B) in
@[simps] def ofCut : (E.cut B).Hom E := ⟨1, by simp, fun h => by simpa using h.1⟩

theorem prod_inf_pow {ι κ : Type} [Finite ι] [Finite κ] (U : Ω.Sub ι) (V : Ω.Sub κ) : (U ⊓ B.pow ι).prod (V ⊓ B.pow κ) = U.prod V ⊓ B.pow _ := by
  ext; simp; tauto

theorem cone_cut (f : A.Hom E) : (f.cut B).cone = f.cone.cut B := by simp [Cx.Hom.cone, Cx.cut, prod_inf_pow]

theorem isIn_cut (e : E.In P) (b : ∀ j, P j B) : (E.cut B).In P := fun n j => (P j).inf (e n j) ((P j).pow (b j))

theorem mono_prev : Monotone fun p : J × ℕ => (p.1, p.2 - 1) := fun _ _ l => ⟨l.1, Nat.sub_le_sub_right l.2 1⟩

variable (X B)

abbrev prev : Cx Ω (J × ℕ) := X.comap _ mono_prev

abbrev layer : Cx Ω (J × ℕ) :=
  { X with
    sub n p := (prev X).sub n p ⊔ (X.cut B).sub n p
    mono n := ((prev X).mono n).sup ((X.cut B).mono n)
    d_mem h := by obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 h; exact mem_sup.2 ⟨_, X.d_mem p, _, (X.cut B).d_mem q, (map_add ..).symm⟩
    bounded := X.bounded.mono fun _ h _ => by simp [h] }

theorem prev_le (n p) : (prev X).sub n p ≤ X.sub n p := X.mono n ⟨le_rfl, Nat.sub_le ..⟩
theorem layer_le (n p) : (layer X B).sub n p ≤ X.sub n p := sup_le (prev_le X n p) inf_le_left

@[simps] def up : (prev X).Hom X := ⟨1, by simp, fun h => by simpa using prev_le X _ _ h⟩
@[simps] def toLayer : (prev X).Hom (layer X B) := ⟨1, by simp, fun h => by rw [Mat.one_app]; exact le_sup_left (a := (prev X).sub _ _) h⟩
@[simps] def ofLayer : (layer X B).Hom X := ⟨1, by simp, fun h => by simpa using layer_le X B _ _ h⟩

abbrev gr : Cx Ω (J × ℕ) := (up X).cone

@[simps] def inner : ((gr X).cut B).Hom (toLayer X B).cone := ⟨1, by simp, fun {n p x} h => by
  replace h : x ∈ ((up X).cut B).cone.sub n p := by simpa only [prod_inf_pow] using h
  rw [Mat.one_app]; exact mem_prod.2 ⟨(mem_prod.1 h).1.1, le_sup_right (a := (prev X).sub _ _) (mem_prod.1 h).2⟩⟩

@[simps] def outer : (toLayer X B).cone.Hom (gr X) := ⟨1, by simp, fun h => by
  rw [Mat.one_app]; exact mem_prod.2 ⟨(mem_prod.1 h).1, layer_le X B _ _ (mem_prod.1 h).2⟩⟩

variable {X B}

abbrev prevHom (f : X.Hom Y) : (prev X).Hom (prev Y) := f.comap _ _
abbrev grHom (f : X.Hom Y) : (gr X).Hom (gr Y) := (up X).coneMap (up Y) (prevHom f) f (by simp)

variable (B) in
@[simps] def layerHom (f : X.Hom Y) : (layer X B).Hom (layer Y B) := ⟨f.mat, f.comm, fun h => by
  obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 h; exact mem_sup.2 ⟨_, f.mem p, _, (f.cut B).mem q, (map_add ..).symm⟩⟩

@[simps] def full (f : X.Hom (layer Y B)) : X.Hom Y := ⟨f.mat, f.comm, fun h => layer_le Y B _ _ (f.mem h)⟩

abbrev leading (f : X.Hom (layer Y B)) : (gr X).Hom (toLayer Y B).cone := (up X).coneMap (toLayer Y B) (prevHom (full f)) f (by simp)

theorem isIn_prev (x : X.In (steps P)) : (prev X).In (steps P) := fun n p => x n (p.1, p.2 - 1)

theorem isIn_layer (x : X.In (steps P)) (b : ∀ j, P j B) : (layer X B).In (steps P) := fun n p =>
  (P _).sup (isIn_prev x n p) (isIn_cut x (fun _ => b _) n p)

variable [Ranked Ω] {σ : Angles (QuasiIsoClass P)}

theorem cl_cone_left {f : A.Hom E} (q : f.IsQuasi) (g : E.Hom Q) (k : A.Hom Q) (h : Factors k f g) (a : A.In P := by cx_in) (e : E.In P := by cx_in)
    (c : Q.In P := by cx_in) : cl P k.cone = cl P g.cone :=
  (q.coneMap k g .id fun x => by simp [h x]).cl_eq (by cx_in) (by cx_in)

theorem cl_cone_right {g : E.Hom Q} (q : g.IsQuasi) (f : A.Hom E) (k : A.Hom Q) (h : Factors k f g) (a : A.In P := by cx_in) (e : E.In P := by cx_in)
    (c : Q.In P := by cx_in) : cl P f.cone = cl P k.cone :=
  (Cx.Hom.IsQuasi.id.coneMap f k q fun x => by simp [h x]).cl_eq (by cx_in) (by cx_in)

theorem scaled_prev (x : X.In (steps P)) (j) : Scaled (atStep σ j) (cl _ (prev X)) 1 (atStep σ (j - 1)) (cl _ X) := fun θ => by
  rw [scaled_atStep σ (isIn_prev x), scaled_atStep σ x]; simp only [one_mul]

theorem sum_pred (f : ℕ → ℝ) (q : ℕ) : ∑ j ∈ range (q + 1), f (j - 1) = ∑ j ∈ range (q + 1), f j + f 0 - f q := by
  rw [sum_range_succ', sum_range_succ]; simp; ring

section
variable (σ) (x : X.In (steps P)) (q : ℕ) (θ : ℝ)
include x

theorem lin_prev : (total σ (q + 1)).lin θ (cl _ (prev X)) =
    (total σ (q + 1)).lin θ (cl _ X) + (atStep σ 0).lin θ (cl _ X) - (atStep σ q).lin θ (cl _ X) := by
  simp only [total_lin, (scaled_prev x _).lin, one_mul]; exact sum_pred (fun j => (atStep σ j).lin θ _) q

theorem above_prev : (total σ (q + 1)).above θ (cl _ (prev X)) =
    (total σ (q + 1)).above θ (cl _ X) + (atStep σ 0).above θ (cl _ X) - (atStep σ q).above θ (cl _ X) := by
  simp only [total_above, (scaled_prev x _).above, one_mul]; exact sum_pred (fun j => (atStep σ j).above θ _) q

theorem above_prev_le : (total σ (q + 1)).above θ (cl _ (prev X)) ≤ 2 * (total σ (q + 1)).above θ (cl _ X) := by
  linarith [above_prev σ x q θ, above_le_total σ θ (cl _ X) q.succ_pos, (atStep σ q).above_nonneg θ (cl _ X)]

theorem below_prev_le : (total σ (q + 1)).below θ (cl _ (prev X)) ≤ 2 * (total σ (q + 1)).below θ (cl _ X) := by
  have := below_le_total σ θ (cl _ X) q.succ_pos
  simp only [total_below, (scaled_prev x _).below, one_mul] at this ⊢
  linarith [sum_pred (fun j => (atStep σ j).below θ (cl _ X)) q, (atStep σ q).below_nonneg θ (cl _ X)]

end

variable (σ P₀ B C) in
structure Splitter : Prop where
  le (j) : P₀ j ≤ P j
  disjoint : Disjoint B C
  left_mem (j) : P j B
  right_mem (j) : P j C
  split {ι : Type} [Finite ι] {j} {U : Ω.Sub ι} : P₀ j U → U ≤ U ⊓ B.pow ι ⊔ U ⊓ C.pow ι
  left {E : Cx Ω J} : E.In P₀ → Scaled σ (cl P (E.cut B)) (rk B) σ (cl P E)
  right {E : Cx Ω J} : E.In P₀ → Scaled σ (cl P (E.cut C)) (rk C) σ (cl P E)

namespace Splitter
variable (s : Splitter P₀ B C σ) (x : X.In (steps P₀))
include s

theorem symm : Splitter P₀ C B σ := ⟨s.le, s.disjoint.symm, s.right_mem, s.left_mem, fun h => (s.split h).trans_eq (sup_comm ..), s.right, s.left⟩

theorem eq_zero {ι : Type} [Finite ι] {v} (b : v ∈ B.pow ι) (c : v ∈ C.pow ι) : v = 0 :=
  funext fun i => congrFun (Lin.Sub.mem_bot.1 (s.disjoint.le_bot ⟨mem_pow.1 b i, mem_pow.1 c i⟩)) ()

include x

theorem isIn : X.In (steps P) := x.mono fun _ => s.le _

omit s x [Ranked Ω] in
theorem _root_.SteinbergForms.Descent.Transport.isQuasi_inner : (inner X B).IsQuasi := by
  let b : (X.cut B).Hom (layer X B) := ⟨1, by simp, fun h => by rw [Mat.one_app]; exact le_sup_right (a := (prev X).sub _ _) h⟩
  have h := isQuasi_coneMap ((up X).cut B) (toLayer X B) (ofCut _ B) b (by simp [b]) (by simp) (by simp)
    (fun n j z h => by simpa [b] using mem_sup.1 h) fun n j u p v q e => ⟨v, ⟨(by simpa [b] using e : u = v) ▸ p, q.2⟩, by simp⟩
  have e (e) : (((up X).cut B).coneMap (toLayer X B) (ofCut _ B) b e).mat = 1 := by ext v (i | i) <;> simp [b]
  exact ⟨fun n j => by simpa only [cycles, prod_inf_pow, e] using! h.surj n j, fun n j => by simpa only [cycles, bounds, prod_inf_pow, e] using! h.inj n j⟩

theorem cl_toLayer : cl (steps P) (toLayer X B).cone = cl _ ((gr X).cut B) :=
  have y := s.isIn x
  (isQuasi_inner.cl_eq (isIn_cut ((isIn_prev y).cone y _) fun _ => s.left_mem _) ((isIn_prev y).cone (isIn_layer y s.left_mem) _)).symm

theorem cl_ofLayer : cl (steps P) (ofLayer X B).cone = cl _ ((gr X).cut C) := by
  have y := s.isIn x
  rw [← cone_cut]
  refine ((isQuasi_coneMap ((up X).cut C) (ofLayer X B) ((toLayer X B).comp (ofCut _ C)) (ofCut _ C) (by simp) (by simp) (by simp)
    (fun n j z h => ?_) fun n j u p v q e => ?_).cl_eq ((isIn_cut (isIn_prev y) fun _ => s.right_mem _).cone (isIn_cut y fun _ => s.right_mem _) _)
      ((isIn_layer y s.left_mem).cone y _)).symm
  · obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 (s.split (x n j) h)
    exact ⟨a, le_sup_right (a := (prev X).sub _ _) p, b, q, by simp⟩
  obtain rfl : u = v := by simpa using e
  obtain ⟨a, p₁, b, r, rfl⟩ := Lin.Sub.mem_sup.1 p
  obtain ⟨a, p₂, c, t, rfl⟩ := Lin.Sub.mem_sup.1 (s.split (isIn_prev x n j) p₁)
  have z := s.eq_zero (v := a + b) (add_mem (s := B.pow _) p₂.2 r.2) (by simpa only [add_right_comm a c b, add_sub_cancel_right] using sub_mem (H := C.pow _) q.2 t.2)
  exact ⟨c, t, by simp [add_right_comm a c b, z]⟩

theorem scaled (q) : Scaled (total σ q) (cl _ (X.cut B)) (rk B) (total σ q) (cl _ X) := fun θ => by
  simp only [total, mul_sum]; refine sum_congr rfl fun j _ => ?_
  rw [scaled_atStep σ (s.isIn x), scaled_atStep σ (isIn_cut (s.isIn x) fun _ => s.left_mem _), one_mul, one_mul]
  exact s.left (E := face X j) (fun n S => x n (S, j)) θ

end Splitter
end SteinbergForms.Descent.Transport
