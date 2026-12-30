import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.SubquotientFlaws

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory QuaternionForms RamanujanBound RamanujanBound.Axes Grand Submodule Hodge
open FormsAsCovers.Sheaf (KoszulIndex)
open scoped ENNReal

variable {R V W ι κ : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Fintype κ] {r : ℕ} {y : Fin (r + 1) → Module.End R V} {p q : ℤ}

local notation "𝔤" => ParametrisedFamilies.gauge R

abbrev all (A : Submodule R V) : Submodule R (ι → V) := pi .univ fun _ => A

def sign (U T : KoszulIndex r) (i : Fin (r + 1)) : ℤ := if i ∈ U ∧ U.erase i = T then Koszul.sign i U else 0

def diff (y : Fin (r + 1) → Module.End R V) (p q : ℤ) : (Idx r p → V) →ₗ[R] Idx r q → V := .pi fun U => ∑ T : Idx r p, ∑ i, sign U.1 T.1 i • y i ∘ₗ .proj T

theorem diff_apply (v U) : diff y p q v U = ∑ T : Idx r p, ∑ i, sign U.1 T.1 i • y i (v T) := by simp [diff]

theorem diff_comm {z} (f : V →ₗ[R] W) (h : ∀ i v, f (y i v) = (z i : Module.End R W) (f v)) (v) : f.compLeft _ (diff y p q v) = diff z p q (f.compLeft _ v) :=
  funext fun _ => by simp [diff_apply, h]

theorem diff_mem {A B : Submodule R V} (h : ∀ i, A ≤ B.comap (y i)) : all A ≤ (all B).comap (diff y p q) := fun _ m _ _ =>
  diff_apply (y := y) .. ▸ sum_mem fun T _ => sum_mem fun i _ => zsmul_mem (K := B) (x := y i _) (h i (m T trivial)) _

variable (y p) in
abbrev closed (A C : Submodule R V) := all A ⊓ (all C).comap (diff y p (p + 1))

variable (y p) in
abbrev bounded (A C : Submodule R V) := (all A).map (diff y (p - 1) p) ⊔ all C

section

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r}
  {φ : B →+* Module.End R V} {A C : Sub 𝒜 φ} {a b : G}

theorem act_cls {x} (m : x ∈ 𝒜 (b - a)) (v : A.row a) : (A.mod C).act a b x (Sub.cls a v) = Sub.cls b ⟨_, A.stable m v.2⟩ := by
  unfold Sub.mod; rw [GrMod.mk'_act m]; rfl

theorem exists_delta (e : a + 𝔸.h = b) (v : Idx r p → A.row a) : ∃ w : Idx r q → A.row b, delta 𝔸 (A.mod C) p q a b (Sub.cls a <| v ·) = (Sub.cls b <| w ·) ∧
    diff (φ <| 𝔸.x ·) p q (v ·) = (w · |>.1) := by
  have mem (U T) := eq_sub_of_add_eq' e ▸ coef_mem (𝔸 := 𝔸) U T
  refine ⟨fun U => ∑ T, ⟨_, A.stable (mem U.1 T.1) (v T).2⟩, funext fun U => by rw [delta_apply, map_sum]; exact Finset.sum_congr rfl fun T _ => act_cls (mem ..) _, funext fun U => ?_⟩
  rw [diff_apply, coe_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [sign, ite_and, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

theorem mem_cycles (v : Idx r p → A.row b) : (Sub.cls b <| v ·) ∈ cycles 𝔸 (A.mod C) p b ↔ diff (φ <| 𝔸.x ·) p (p + 1) (v ·) ∈ all (C.row (b + 𝔸.h)) := by
  obtain ⟨w, e, k⟩ := exists_delta (𝔸 := 𝔸) (C := C) (q := p + 1) rfl v
  rw [cycles, LinearMap.mem_ker, e, k]; simp [funext_iff]

theorem mem_bounds (v : Idx r p → A.row b) : (Sub.cls b <| v ·) ∈ bounds 𝔸 (A.mod C) p b ↔ (v · |>.1) ∈ bounded (φ <| 𝔸.x ·) p (A.row (b - 𝔸.h)) (C.row b) := by
  have this (u : Idx r (p - 1) → A.row (b - 𝔸.h)) : delta 𝔸 (A.mod C) _ p _ b (Sub.cls _ <| u ·) = (Sub.cls b <| v ·) ↔ (v · |>.1) - diff (φ <| 𝔸.x ·) _ p (u ·) ∈ all (C.row b) := by
    obtain ⟨w, e, k⟩ := exists_delta (𝔸 := 𝔸) (C := C) (q := p) (sub_add_cancel ..) u
    rw [e, k, eq_comm, funext_iff]
    exact forall_congr' fun T => by rw [← sub_eq_zero, ← map_sub, Sub.cls_eq_zero]; simp
  refine (Sub.cls_surjective _).comp_left.exists.trans ((exists_congr this).trans ⟨fun ⟨u, m⟩ => mem_sup.2 ⟨_, ⟨_, fun T _ => (u T).2, rfl⟩, _, m, add_sub_cancel ..⟩, fun m => ?_⟩)
  obtain ⟨_, ⟨u, k, rfl⟩, w, l, e⟩ := mem_sup.1 m
  exact ⟨fun T => ⟨_, k T trivial⟩, by rwa [← e, add_sub_cancel_left]⟩

theorem homol_mod [BigLength R] : homol 𝔸 (A.mod C) p b = 𝔤 (closed (φ <| 𝔸.x ·) p (A.row b) (C.row (b + 𝔸.h))) (bounded (φ <| 𝔸.x ·) p (A.row (b - 𝔸.h)) (C.row b)) := by
  have : ((A.row b).subtype.compLeft (Idx r p)).range = all (A.row b) := by rw [LinearMap.range_compLeft, range_subtype]
  rw [homol, ← (𝔤).comap_eq (f := (Sub.cls (A := A) (C := C) b).compLeft (Idx r p)) (Sub.cls_surjective _).comp_left, closed, ← this, ← (𝔤).comap_comap]
  congr 1 <;> ext v
  exacts [mem_cycles v, mem_bounds v]

theorem axis_mem {v} (m : v ∈ closed (φ <| 𝔸.x ·) p (A.row b) (C.row (b + 𝔸.h))) (i) : (φ (𝔸.x i)).compLeft _ v ∈ bounded (φ <| 𝔸.x ·) p (A.row b) (C.row (b + 𝔸.h)) := by
  have mem := (add_sub_cancel_left b 𝔸.h).symm ▸ 𝔸.mem i
  simpa using! (mem_bounds (𝔸 := 𝔸) (C := C) fun T => ⟨_, A.stable mem (m.1 T trivial)⟩).1 (Set.mem_of_eq_of_mem (funext fun T => (act_cls mem ⟨_, m.1 T trivial⟩).symm)
    (times_mem_of_span (b := b + 𝔸.h) ((mem_cycles fun T => ⟨_, m.1 T trivial⟩).2 m.2) (Ideal.subset_span ⟨i, rfl⟩)))

end

theorem exists_poly {A : Type} [Ring A] {z : ι → A} (comm : ∀ i j, Commute (z i) (z j)) : ∃ ρ : MvPolynomial ι ℤ →+* A, ∀ i, ρ (.X i) = z i :=
  let K := Subring.centralizer (Set.range z)
  ⟨(K.subtype.comp (Subring.center K).subtype).comp (MvPolynomial.eval₂Hom (Int.castRingHom _) fun i =>
    ⟨⟨z i, Set.forall_mem_range.2 (comm · i)⟩, Subring.mem_center_iff.2 fun a => Subtype.ext (a.2 _ ⟨i, rfl⟩).symm⟩), by simp⟩

theorem diff_diff (comm : ∀ i j, Commute (y i) (y j)) (v) : diff y p (p + 1) (diff y (p - 1) p v) = 0 := by
  obtain ⟨ρ, vars⟩ := exists_poly comm
  obtain rfl : (ρ <| (space r).x ·) = y := funext vars
  let A : Sub (spaceDeg r) ρ := ⟨⊤, by simp⟩
  let C : Sub (spaceDeg r) ρ := ⟨⊥, by simp⟩
  obtain ⟨w, e, k⟩ := exists_delta (𝔸 := space r) (A := A) (C := C) (a := 0) (q := p) rfl (⟨v ·, trivial⟩)
  exact (congrArg _ k).trans (funext ((mem_cycles (C := C) w).1 (e ▸ delta_delta (sub_add_cancel ..) rfl rfl rfl _) · trivial))

structure Ray (R V : Type) [Ring R] [AddCommGroup V] [Module R V] where
  (top bot : ℤ → Submodule R V)

namespace Ray

variable (M N : Ray R V) {x : Fin (r + 1) → Module.End R V} {η : ℝ≥0∞}

def maps (n : ℤ) : AddSubgroup (Module.End R V) where
  carrier := {f | ∀ a, M.top a ≤ (N.top (a + n)).comap f ∧ M.bot a ≤ (N.bot (a + n)).comap f}
  zero_mem' := by simp
  add_mem' f g a := ⟨fun _ m => (N.top _).add_mem ((f a).1 m) ((g a).1 m), fun _ m => (N.bot _).add_mem ((f a).2 m) ((g a).2 m)⟩
  neg_mem' := by simp

variable {M N} in
theorem mul_maps {m n f g} (h : f ∈ M.maps N n) (k : g ∈ M.maps M m) : f * g ∈ M.maps N (m + n) := fun a =>
  add_assoc a m n ▸ ⟨fun _ v => (h _).1 ((k a).1 v), fun _ v => (h _).2 ((k a).2 v)⟩

variable (y) in
def ideal (n : ℤ) : AddSubgroup (Module.End R V) := .closure {f | ∃ b ∈ M.maps N (n - 1), (∀ i, Commute b (y i)) ∧ ∃ i, b * y i = f}

variable (x) in
def monomials : ℕ → Set (Module.End R V)
  | 0 => {1}
  | n + 1 => .image2 (fun f i => f * x i) (monomials n) .univ

variable [BigLength R]

variable (y p) in
def homology (n : ℤ) : ℝ≥0∞ := 𝔤 (closed y p (M.top n) (M.bot (n + 1))) (bounded y p (M.top (n - 1)) (M.bot n))

set_option maxHeartbeats 800000 in
theorem homology_le {s : Module.End R V} {m p : ℕ} {c : ℤ} (comm : ∀ f ∈ Set.range x ∪ .range y, f ∈ M.maps M 1 ∧ ∀ g ∈ Set.range x ∪ .range y, Commute f g)
    (map : s ∈ M.maps N 0) (past : ∀ i, Commute s (y i)) (next : ∀ i n, N.bot n ≤ (N.bot (n + 1)).comap (y i)) (mem : ∀ f ∈ monomials x m, s * f ∈ ideal y M N m)
    (reg : ∀ k q : ℕ, k ≤ (p + 1) * (m + 3) → M.homology x q (c + k + q) ≤ η)
    (inv : ∀ n ∈ Set.Icc c (c + (p + 2) * (m + 3)), 𝔤 (M.top n ⊓ (N.bot n).comap s) (M.bot n) ≤ η ∧ 𝔤 (N.top n) ((M.top n).map s ⊔ N.bot n) ≤ η) :
    M.homology y p (c + p) ≤ (r + 2) ^ m * (axesCostRecursionConstant r m (p + 1) * η) := by
  let z : Fin (r + 1 + r + 1) → _ := Fin.append (m := r + 1) (n := r + 1) x y
  have left (i) : z (Fin.castAdd (r + 1) i) = x i := Fin.append_left ..
  have right (i) : z (Fin.natAdd (r + 1) i) = y i := Fin.append_right ..
  have both : ∀ i, z i ∈ Set.range x ∪ .range y := Fin.addCases (m := r + 1) (n := r + 1) (fun i => .inl ⟨i, (left i).symm⟩) fun i => .inr ⟨i, (right i).symm⟩
  clear_value z
  obtain ⟨ρ, vars⟩ := exists_poly fun i j => (comm _ (both i)).2 _ (both j)
  have ind (S : ℤ → AddSubgroup (Module.End R V)) (one : 1 ∈ S 0) (mul : ∀ n, ∀ f ∈ S n, ∀ i, f * z i ∈ S (n + 1)) {n w} (k : w ∈ spaceDeg (r + 1 + r) n) : ρ w ∈ S n := by
    rw [← DirectSum.decompose_of_mem_same _ k]; clear k
    induction w using MvPolynomial.induction_on generalizing n with
    | C a =>
      have k : .C a ∈ spaceDeg (r + 1 + r) 0 := MvPolynomial.isWeightedHomogeneous_C ..
      obtain rfl | no := eq_or_ne 0 n
      · rw [DirectSum.decompose_of_mem_same _ k]; simpa using zsmul_mem one a
      · rw [DirectSum.decompose_of_mem_ne _ k no]; simp
    | add p q x y => simpa using add_mem (x (n := n)) y
    | mul_X p i x =>
      obtain ⟨n, rfl⟩ := add_right_surjective 1 n
      exact Set.mem_of_eq_of_mem ((congrArg ρ (DirectSum.coe_decompose_mul_add_of_right_mem _ ((space _).mem i))).trans ((map_mul ..).trans (congrArg _ (vars i)))) (mul n _ x i)
  have deg {a b w} (k : w ∈ spaceDeg _ (b - a)) := add_sub_cancel a b ▸ ind (M.maps M) (fun _ => by simp [Module.End.one_eq_id])
    (fun n f h i => add_comm 1 n ▸ mul_maps h (comm _ (both i)).1) k a
  let A : Sub (spaceDeg (r + 1 + r)) ρ := ⟨M.top, fun _ _ _ k => (deg k).1⟩
  let C : Sub (spaceDeg (r + 1 + r)) ρ := ⟨M.bot, fun _ _ _ k => (deg k).2⟩
  have cy (i j) := (comm _ (both i)).2 _ (.inr ⟨j, rfl⟩)
  have into {w} (k : w ∈ spaceDeg (r + 1 + r) m) : s * ρ w ∈ ideal y M N m := by
    let S (n : ℤ) := AddSubgroup.closure {f | (s * f ∈ M.maps N n ∧ ∀ i, Commute (s * f) (y i)) ∧
      ((∃ k : ℕ, n = k ∧ f ∈ monomials x k) ∨ ∃ b ∈ M.maps N (n - 1), (∀ i, Commute b (y i)) ∧ ∃ i, b * y i = s * f)}
    refine (AddSubgroup.closure_le ((ideal y M N m).comap (.mulLeft s))).2 ?_ (ind S (AddSubgroup.subset_closure ⟨⟨map, past⟩, .inl ⟨0, rfl, rfl⟩⟩)
      (fun n f h i => (AddSubgroup.closure_le (.comap (.mulRight (z i)) (S (n + 1)))).2 (fun f h => AddSubgroup.subset_closure
        ⟨⟨mul_assoc s f _ ▸ add_comm 1 n ▸ mul_maps (f := s * f) h.1.1 (comm _ (both i)).1, fun j => (h.1.2 j).mul_left (cy i j)⟩, ?_⟩) h) k)
    · rintro f ⟨-, ⟨k, e, h⟩ | h⟩; exacts [mem f (Nat.cast_injective e ▸ h), AddSubgroup.subset_closure h]
    rw [add_sub_cancel_right]
    obtain ⟨j, e⟩ | ⟨j, e⟩ := both i; swap; · exact .inr ⟨_, h.1.1, h.1.2, j, by rw [e]; rfl⟩
    obtain ⟨k, rfl, o⟩ | ⟨b, h, k, j, e⟩ := h.2
    · exact .inl ⟨k + 1, rfl, f, o, j, trivial, congrArg _ e⟩
    exact .inr ⟨_, add_sub_cancel 1 n ▸ mul_maps h (comm _ (both i)).1, fun j => (k j).mul_left (cy i j), j, by rw [(cy i j).right_comm, e]; rfl⟩
  have (e : Fin (r + 1) → _) : ∃ 𝔸 : Axes (spaceDeg (r + 1 + r)) r, 𝔸.h = 1 ∧ (ρ <| 𝔸.x ·) = (z <| e ·) :=
    ⟨⟨1, (.X <| e ·), fun _ => (space _).mem _, fun _ _ => .all .., fun g _ => (space _).strong g _⟩, rfl, funext fun _ => vars _⟩
  obtain ⟨⟨𝔸, one, ex⟩, 𝔹, two, ey⟩ := And.intro (this (Fin.castAdd (r + 1))) (this (Fin.natAdd (r + 1)))
  rw [funext left] at ex; rw [funext right] at ey
  refine le_of_eq_of_le (by rw [homol_mod, ey, two, nsmul_one]; rfl) (homol_le (𝔸 := 𝔸) (𝔸' := 𝔹) (M := A.mod C) (c := c) (p := p)
    (fun k q j a b => ?_) fun k a j b => ?_)
  · rw [homol_mod, ex]; simpa only [one, two, nsmul_one, Nat.cast_add, ← add_assoc] using! reg (k + j) q (by nlinarith)
  have range : c + j ≤ c + k • 𝔸.h + j • 𝔹.h + m • 𝔸.h ∧
    c + k • 𝔸.h + j • 𝔹.h + m • 𝔸.h ≤ c + (p + 2) * (m + 3) := by simp only [one, two, nsmul_one]; zify at a b; constructor <;> nlinarith
  generalize c + k • 𝔸.h + j • 𝔹.h + m • 𝔸.h = n at range
  let π := (Sub.cls (A := A) (C := C) n).compLeft (Idx r j)
  let i := (A.row n).subtype.compLeft (Idx r j)
  have push {b : Module.End R V} (k : ∀ i, Commute b (y i)) (v) := diff_comm (p := j - 1) (q := j) (z := y) b (fun i => LinearMap.congr_fun (k i)) v
  refine ((𝔤).mono (X' := .map π (.comap i ((bounded y j (N.top (n - 1)) (N.bot n)).comap (s.compLeft _)))) (Y' := .map π (.comap i (bounded y j (M.top (n - 1)) (M.bot n))))
    (iSup₂_le fun w h => map_le_iff_le_comap.2 fun v cycle => ?_) (map_le_iff_le_comap.2 fun v h => mem_comap.2 (show π v ∈ _ from (mem_bounds (𝔸 := 𝔹) (A := A) (C := C) v).2 (by rw [ey, two]; exact h)))).trans (((𝔤).map_le ..).trans ?_)
  · obtain ⟨v, rfl⟩ := (Sub.cls_surjective _).comp_left v
    have deg := (sub_sub_cancel n (m • 𝔸.h)).symm ▸ h
    refine ⟨fun T => ⟨_, A.stable deg (v T).2⟩, ?_, funext fun T => (act_cls deg _).symm⟩
    have kill := axis_mem (A := A) (v := (v ·)) ⟨fun T _ => (v T).2, (mem_cycles v).1 cycle⟩
    change (s * ρ w).compLeft _ (v · |>.1) ∈ bounded ..
    generalize (v · |>.1) = v at kill
    simp only [congrFun ey, one, two, nsmul_one] at kill h
    refine AddSubgroup.closure_induction (p := fun f _ => f.compLeft _ v ∈ bounded y j (N.top (n - 1)) (N.bot n)) ?_ (zero_mem _) (fun _ _ _ _ => add_mem) (fun _ _ => neg_mem) (into h)
    rintro _ ⟨b, h, k, l, rfl⟩
    obtain ⟨_, ⟨u, top, rfl⟩, w, bot, e⟩ := mem_sup.1 (kill l)
    exact mem_sup.2 ⟨_, ⟨b.compLeft _ u, fun T _ => (show n - m + (m - 1) = n - 1 by ring) ▸ (h _).1 (top T trivial), (push k u).symm⟩, b.compLeft _ w,
      fun T _ => (show n - m + 1 + (m - 1) = n by ring) ▸ (h _).2 (bot T trivial), by rw [← map_add, e]; rfl⟩
  have count {q : ℤ} {X Y : Submodule R V} (l : 0 ≤ q → 𝔤 X Y ≤ η) : 𝔤 (all (ι := Idx r q) X) (all Y) ≤ 2 ^ (r + 1) * η :=
    gauge_le_idx _ (fun T : Idx r q => .proj T) (fun T _ m => m T trivial) (fun _ m T _ => m T) l
  rw [(𝔤).comap_comap, LinearMap.range_compLeft, range_subtype]
  refine ((𝔤).triangle _ (all (M.top n) ⊓ (bounded y j ((M.top (n - 1)).map s) (N.bot n)).comap (s.compLeft _)) _).trans (add_le_add ?_ ?_)
  · refine ((𝔤).inf_inf ..).trans (((add_le_add ((𝔤).self _).le ((𝔤).comap_le ..)).trans_eq (zero_add _)).trans (((𝔤).sup_le_add ..).trans ?_))
    rw [(𝔤).eq_zero (X := all (N.bot n)) le_sup_right, add_zero]
    refine le_trans (le_trans ((𝔤).anti_right ?_) ((𝔤).map_le ..)) (count fun _ => (inv (n - 1) ⟨by lia, by lia⟩).2)
    rintro _ ⟨v, h, rfl⟩
    choose u a w b e using fun T => mem_sup.1 (h T trivial)
    exact mem_sup.2 ⟨_, ⟨u, fun T _ => a T, rfl⟩, _, diff_mem (fun i => by simpa using next i (n - 1)) (fun T _ => b T), by rw [← map_add]; exact congrArg _ (funext e)⟩
  refine le_trans (((𝔤).mono_left ?_).trans (((𝔤).sup_sup ((all (M.top (n - 1))).map (diff y _ j)) _ _ _).trans_eq (by rw [(𝔤).self, zero_add]))) (count fun _ => (inv n ⟨by lia, range.2⟩).1)
  rintro v ⟨top, h⟩
  obtain ⟨_, ⟨_, o, rfl⟩, w, bot, e⟩ := mem_sup.1 h
  choose u k eq using (o · trivial)
  obtain rfl : s.compLeft _ u = _ := funext eq
  refine mem_sup.2 ⟨_, ⟨u, fun T _ => k T, rfl⟩, v - _, fun T _ => ⟨sub_mem (top T trivial) (diff_mem (fun i => by simpa using ((comm _ (.inr ⟨i, rfl⟩)).1 (n - 1)).1)
    (fun T _ => k T) T trivial), ?_⟩, add_sub_cancel ..⟩
  rw [eq_sub_of_add_eq' e, ← push past, ← map_sub] at bot; exact bot T trivial

end Ray

end FormsAsCovers.Summit.Robustness.Compare
