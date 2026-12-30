import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
namespace SteinbergForms.Leaf.Morse
open RamanujanBound RamanujanBound.Variety CategoryTheory Function

def rate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | e + 1, n => (n + 1) ^ e

@[gcongr] theorem rate_mono {e e' n n'} (h : e ≤ e') (l : n ≤ n') : rate e n ≤ rate e' n' := by
  obtain _ | e := e; · exact Nat.zero_le _
  obtain _ | e' := e'; · omega
  simp only [rate]; gcongr <;> omega

section
variable {G : Type} [AddCommGroup G] {A B : Set G} {e e' m n : ℕ} {a b d d' : G} {f q : G → ℕ∞}

inductive Ball (A : Set G) : ℕ → G → Prop
  | zero (n : ℕ) : Ball A n 0
  | step {n : ℕ} {d a : G} : Ball A n d → a ∈ A → Ball A (n + 1) (d + a)

theorem Ball.mono (h : Ball B m d) (s : B ⊆ A) (l : m ≤ n) : Ball A n d := by
  induction h generalizing n with
  | zero => exact .zero _
  | step _ a ih =>
    obtain _ | n := n; · omega
    exact (ih (by omega)).step (s a)

theorem Ball.add (h : Ball A n d) (k : Ball A m d') : Ball A (n + m) (d + d') := by
  induction k with
  | zero => simpa using h.mono le_rfl (Nat.le_add_right ..)
  | step _ a ih => simpa only [add_assoc] using ih.step a

theorem Ball.nsmul (h : a ∈ A) : ∀ n : ℕ, Ball A n (n • a)
  | 0 => by simpa using .zero 0
  | n + 1 => succ_nsmul a n ▸ (nsmul h n).step h

theorem Ball.zsmul (h : a ∈ A) (k : -a ∈ A) (n : ℤ) : Ball A n.natAbs (n • a) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  exacts [by simpa using nsmul h n, by simpa using nsmul k n]

theorem Ball.sum {ι : Type} {d : ι → G} (t : Finset ι) (h : ∀ i, Ball A n (d i)) : Ball A (t.card * n) (∑ i ∈ t, d i) := by
  induction t using Finset.cons_induction with
  | empty => exact .zero _
  | cons i t _ ih => rw [Finset.sum_cons, Finset.card_cons, add_one_mul, add_comm]; exact (h i).add ih

def Grows (A : Set G) (e : ℕ) (f : G → ℕ∞) : Prop := ∀ g, ∃ C : ℕ, ∀ n d, Ball A n d → f (d + g) ≤ 2 ^ (C * rate e n)

theorem Grows.one : Grows A e 1 := fun _ => ⟨0, by simp⟩

theorem Grows.mul (h : Grows A e f) (k : Grows A e q) : Grows A e (f * q) := fun g =>
  let ⟨C, h⟩ := h g; let ⟨D, k⟩ := k g
  ⟨C + D, fun n d b => by rw [add_mul, pow_add]; exact mul_le_mul' (h n d b) (k n d b)⟩

theorem Grows.mono (h : Grows A e f) (l : q ≤ f) (s : e ≤ e') : Grows A e' q := fun g =>
  (h g).imp fun C h n d b => (l _).trans ((h n d b).trans (pow_le_pow_right₀ one_le_two (by gcongr)))

theorem Grows.shift (h : Grows A e f) (a : G) : Grows A e fun d => f (d + a) := fun g => by simpa only [add_assoc] using h (g + a)

def Step (A : Set G) (e : ℕ) (f : G → ℕ∞) (a : G) : Prop := ∃ q, Grows A e q ∧ ∀ d, f (d + a) ≤ f d * q d

theorem Step.add (h : Step A e f a) (k : Step A e f b) : Step A e f (a + b) := by
  obtain ⟨p, P, h⟩ := h; obtain ⟨q, Q, k⟩ := k
  exact ⟨_, P.mul (Q.shift a), fun d => by grw [← add_assoc, k, h, mul_assoc]; rfl⟩

theorem exists_path (fin : B.Finite) (s : B ⊆ A) (h : ∀ a ∈ B, Step A e f a) (g : G) :
    ∃ C : ℕ, ∀ n d m d', Ball A n d → Ball B m d' → f (d + d' + g) ≤ f (d + g) * 2 ^ (C * m * rate e (n + m)) := by
  choose! q Q h using h
  choose! C k using fun a m => Q a m g
  obtain ⟨D, l⟩ := (fin.image C).bddAbove
  refine ⟨D, fun n d m d' b c => ?_⟩
  induction c with
  | zero => rw [add_zero]; exact le_mul_of_one_le_right' (one_le_pow₀ one_le_two)
  | @step m d' a c i ih =>
    grw [show d + (d' + a) + g = d + d' + g + a by abel, h a i, ih, k a i _ _ (b.add (c.mono s le_rfl)), mul_assoc, ← pow_add, mul_add, add_mul, mul_one]
    have := l ⟨a, i, rfl⟩
    exact mul_le_mul' le_rfl (pow_le_pow_right₀ one_le_two (by gcongr <;> omega))

theorem mul_rate_le (l : m ≤ n) : m * rate e n ≤ rate (e + 1) n := by
  obtain _ | e := e; · simp [rate]
  simp only [rate, pow_succ']; gcongr; omega

theorem Ball.split (h : Ball (A ∪ B) n d) : ∃ i j a b, Ball A i a ∧ Ball B j b ∧ n = i + j ∧ d = a + b := by
  induction h with
  | zero n => exact ⟨n, 0, 0, 0, .zero _, .zero _, by simp⟩
  | step _ m ih =>
    obtain ⟨i, j, a, b, x, y, rfl, rfl⟩ := ih
    obtain m | m := m
    exacts [⟨_, _, _, _, x.step m, y, by omega, by abel⟩, ⟨_, _, _, _, x, y.step m, by omega, by abel⟩]

theorem Grows.union (h : Grows A (e + 1) f) (fin : B.Finite) (s : ∀ a ∈ B, Step (A ∪ B) e f a) : Grows (A ∪ B) (e + 1) f := fun g => by
  obtain ⟨C, h⟩ := h g
  obtain ⟨D, k⟩ := exists_path fin Set.subset_union_right s g
  refine ⟨C + D, fun n d b => ?_⟩
  obtain ⟨i, j, a, b, x, y, rfl, rfl⟩ := b.split
  grw [k _ _ _ _ (x.mono Set.subset_union_left le_rfl) y, h _ _ (x.mono le_rfl (i.le_add_right j)), ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by grw [mul_assoc, mul_rate_le (j.le_add_left i), add_mul])

theorem Grows.of_step (h : ∀ g, f g ≠ ⊤) (fin : A.Finite) (s : ∀ a ∈ A, Step A e f a) : Grows A (e + 1) f := by
  have : Grows ∅ (e + 1) f := fun g => by
    obtain ⟨C, c⟩ := ENat.ne_top_iff_exists.1 (h g)
    refine ⟨C, ?_⟩
    rintro n d (_ | ⟨_, ⟨⟩⟩)
    rw [zero_add, ← c]
    exact_mod_cast (Nat.le_mul_of_pos_right C (show 0 < rate (e + 1) n by simp [rate])).trans Nat.lt_two_pow_self.le
  simpa using this.union fin (by simpa)

def Mixed (A B T : Set G) (e : ℕ) (f : G → ℕ∞) : Prop :=
  ∃ C : ℕ, ∀ n d m d', Ball A n d → Ball B m d' → ∀ t ∈ AddSubmonoid.closure T, f (d + d' + t) ≤ 2 ^ (C * ((m + 1) * rate e (n + m)))

theorem Grows.mixed {T} (h : Grows A e f) (fin : B.Finite) (s : ∀ a, Step (A ∪ B) e f a) (free : ∀ t ∈ T, ∀ d, f (d + t) ≤ f d) (g : G) :
    Mixed A B T e fun d => f (d + g) := by
  have le {t} (m : t ∈ AddSubmonoid.closure T) : ∀ d, f (d + t) ≤ f d :=
    AddSubmonoid.closure_induction free (by simp) (fun _ _ _ _ a b d => by grw [← add_assoc, b, a]) m
  obtain ⟨C, h⟩ := h g
  obtain ⟨D, k⟩ := exists_path fin Set.subset_union_right (fun a _ => s a) g
  refine ⟨C + D, fun n d m d' x y t i => ?_⟩
  dsimp only
  grw [add_right_comm _ t, le i, k _ _ _ _ (x.mono Set.subset_union_left le_rfl) y, h _ _ (x.mono le_rfl (n.le_add_right m)), ← pow_add]
  exact pow_le_pow_right₀ one_le_two (Nat.le.intro (k := (C * m + D) * rate e (n + m)) (by ring))
end

variable {k : Type} [CommRing k] {X : Variety k} {M N Q : X.Mod} {i : ℕ} {a d : X.G}

noncomputable def size (i : ℕ) (M : X.Mod) (d : X.G) : ℕ∞ := ENat.card ((M.H i).deg d)

theorem size_twist : size i (M.twist a) d = size i M (d + a) := congrArg (fun S : Submodule k (X.H i M) => ENat.card S) (M.cohomologyDegreePart_twist a i d)

theorem card_exact (f : M ⟶ N) (g : N ⟶ Q) (e : Exact f.hom g.hom) : ENat.card (N.deg d) ≤ ENat.card (M.deg d) * ENat.card (Q.deg d) := by
  have : Surjective fun p : M.deg d × Q.deg d => f.part d p.1 + invFun (g.part d) p.2 := fun n => by
    have z : g.part d (n - invFun (g.part d) (g.part d n)) = 0 := by rw [map_sub, invFun_eq (f := g.part d) ⟨n, rfl⟩, sub_self]
    obtain ⟨m, h, q⟩ := Mod.exists_preimage f (n - invFun (g.part d) (g.part d n)).2 ((e _).1 (congrArg Subtype.val z))
    exact ⟨(⟨m, h⟩, g.part d n), eq_sub_iff_add_eq.1 (Subtype.ext q)⟩
  exact (ENat.card_le_card_of_injective (injective_surjInv this)).trans (ENat.card_prod ..).le

theorem size_bot (h : (M.H i).deg d = ⊥) : size i M d ≤ 1 := by
  rw [size, h]; exact (ENat.card_le_one_iff_subsingleton _).2 inferInstance

theorem size_null (h : X.Null M) : size i M d ≤ 1 := size_bot (h.H_eq_bot i d)

section
variable {f : M ⟶ N} {g : N ⟶ Q} (E : X.ShortExact f.hom g.hom)
include E

theorem size_le₀ : size 0 M d ≤ size 0 N d :=
  ENat.card_le_card_of_injective (f := (Mod.mapH f 0).part d) fun _ _ e => Subtype.ext (E.injective (congrArg Subtype.val e))

theorem size_le₁ : size 1 M d ≤ size 0 Q d * size 1 N d := card_exact (E.delta 0) (Mod.mapH f 1) (E.exact₁ 0)

theorem size_le₂ : size i N d ≤ size i M d * size i Q d := card_exact (Mod.mapH f i) (Mod.mapH g i) (E.exact₂ i)
end

abbrev sheaf (x : X.Point) : X.Mod := X.O.quot x.ideal

variable [X.Projective] {x : X.Point} {A : Set X.G} {T : Set X.Point} {e : ℕ}

theorem size_induction (h : X.Coherent M) {P : (X.G → ℕ∞) → Prop} (one : P 1) (mul : ∀ f g q, P f → P g → q ≤ f * g → P q)
    (point : ∀ x ∈ X.supp M, ∀ g, P fun d => size i (sheaf x) (d + g)) : P (size i M) := by
  have null (N : X.Mod) (h : X.Null N) : P (size i N) := mul _ _ _ one one fun _ => by simpa using size_null h
  obtain ⟨S, _, fg, n⟩ := h.exists_homog
  have := Module.Finite.iff_fg.2 fg
  refine mul _ _ _ ?_ (null (M.quot S) n) fun _ => size_le₂ (f := M.incl S) (g := M.toQuot S) (.sub S)
  refine (M.sub S).devissage (P := fun N => P (size i N)) (fun N _ => null N) (fun x m g => ?_) fun _ _ _ _ _ _ f g a b c p q =>
    mul _ _ _ p q fun _ => size_le₂ (f := f) (g := g) (.of_exact a c b)
  convert point x (supp_sub S m) g using 1
  exact funext fun _ => size_twist

theorem size_ne_top (h : Finite (k ⧸ x.ideal.comap (algebraMap k X.A))) (d) : size i (sheaf x) d ≠ ⊤ := by
  have t : Module.IsTorsionBySet k (((sheaf x).H i).deg d) (x.ideal.comap (algebraMap k X.A)) := fun c a => Subtype.ext <|
    smul_H_eq_zero (a := algebraMap k X.A a) (by rintro ⟨m⟩; exact (Submodule.Quotient.mk_eq_zero _).2 (x.ideal.mul_mem_right m a.2)) c.1
  let _ := t.module
  have := Coherent.finite_H (M := sheaf x) .of_finite i d
  have := Module.Finite.of_restrictScalars_finite k (k ⧸ x.ideal.comap (algebraMap k X.A)) (((sheaf x).H i).deg d)
  have := Module.finite_of_finite (k ⧸ x.ideal.comap (algebraMap k X.A)) (M := ((sheaf x).H i).deg d)
  exact ENat.card_lt_top_of_finite.ne

def Cut (x : X.Point) (a : X.G) (T : Set X.Point) : Prop := ∃ Q : X.Mod, X.Coherent Q ∧ X.supp Q ⊆ T ∧ ∀ d,
  (∀ i, size i (sheaf x) (d + a) ≤ size i (sheaf x) d * size i Q (d + a)) ∧ size 0 (sheaf x) (d + -a) ≤ size 0 (sheaf x) d ∧
    size 1 (sheaf x) (d + -a) ≤ size 1 (sheaf x) d * size 0 Q d

theorem Cut.of_forms {s t : X.Form} (hs : s.val ∉ x.ideal) (ht : t.val ∉ x.ideal) (deg : s.deg = t.deg + a)
    (h : ∀ y ≥ x, ∃ u, ∃ v ∉ y.ideal, v * s.val - u * t.val ∈ x.ideal ∧ (u ∈ y.ideal → y ∈ T)) : Cut x a T := by
  let N := sheaf x
  let α := N.mulTwist s (-a) t.deg (by rw [deg]; abel)
  let β := N.mul t
  let I := α.hom.range ⊔ β.hom.range
  have : (N.twist t.deg).Homog I := inferInstanceAs ((N.twist t.deg).Homog (α.hom.range ⊔ β.hom.range))
  let f := Mod.lift α I fun m => Submodule.mem_sup_left ⟨m, rfl⟩
  let g := Mod.lift β I fun m => Submodule.mem_sup_right ⟨m, rfl⟩
  have inj {c} (n : c ∉ x.ideal) : Injective (LinearMap.lsmul X.A N c) := (injective_iff_map_eq_zero _).2 <| by
    rintro ⟨m⟩ z; exact (Submodule.Quotient.mk_eq_zero _).2 ((x.isPrime.mem_or_mem ((Submodule.Quotient.mk_eq_zero _).1 z)).resolve_left n)
  have kill {c} (n : c ∈ x.ideal) : ∀ m : N, c • m = 0 := by rintro ⟨m⟩; exact (Submodule.Quotient.mk_eq_zero _).2 (x.ideal.mul_mem_right m n)
  have swap {u v} (e : v * s.val - u * t.val ∈ x.ideal) (m : N) : v • s.val • m = u • t.val • m := by
    rw [← sub_eq_zero, ← mul_smul, ← mul_smul, ← sub_smul, kill e]
  have short {M} (f : M ⟶ (N.twist t.deg).sub I) (i : Injective f.hom) : X.ShortExact f.hom (Mod.toQuot _ f.hom.range).hom :=
    .of_exact i (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
  have supp {M} (f : M ⟶ (N.twist t.deg).sub I) {y} (m : y ∈ X.supp (Mod.coker f)) :
      x ≤ y ∧ ∀ c, (∀ p q : N, ∃ r, (f r).1 = c • (s.val • p + t.val • q)) → c ∈ y.ideal := by
    refine ⟨supp_quot_ring.subset (supp_sub I (supp_quot _ m)), fun c e => by_contra fun n => notMem_supp.2 ?_ m⟩
    rintro ⟨m⟩
    obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, z⟩ := Submodule.mem_sup.1 m.2
    exact ⟨c, n, (Submodule.Quotient.mk_eq_zero _).2 ((e p q).imp fun r e => Subtype.ext (e.trans congr(c • $z)))⟩
  have F := short f fun _ _ e => inj hs (congrArg Subtype.val e)
  have G := short g fun _ _ e => inj ht (congrArg Subtype.val e)
  have null : X.Null (Mod.coker g) := (Mod.null_iff _).2 <| Set.eq_empty_of_forall_notMem fun y m => by
    obtain ⟨u, v, n, e, -⟩ := h y (supp g m).1
    exact n ((supp g m).2 v fun p q => ⟨u • p + v • q, show t.val • (u • p + v • q) = _ by rw [smul_add v, swap e]; module⟩)
  have le (i d) : size i ((N.twist t.deg).sub I) d ≤ size i N d := (size_le₂ G).trans (mul_le_of_le_one_right' (size_null null))
  have ge (i d) : size i N d ≤ size i ((N.twist t.deg).sub I) d := by
    obtain _ | i := i; · exact size_le₀ G
    exact (card_exact (G.delta i) (Mod.mapH g _) (G.exact₁ i)).trans (mul_le_of_le_one_left' (size_null null))
  refine ⟨Mod.coker f, .of_finite, fun y m => ?_, fun d => ⟨fun i => ?_, ?_, ?_⟩⟩
  · obtain ⟨u, v, -, e, k⟩ := h y (supp f m).1
    exact k ((supp f m).2 u fun p q => ⟨u • p + v • q, show s.val • (u • p + v • q) = _ by rw [smul_add u, ← swap e]; module⟩)
  · grw [ge, size_le₂ F, size_twist, add_neg_cancel_right]
  · grw [← size_twist, size_le₀ F, le]
  · grw [← size_twist, size_le₁ F, le, mul_comm]

def Bound (i : ℕ) (A : Set X.G) (e : ℕ) (T : Set X.Point) : Prop := ∀ x ∈ T, Grows A e (size i (sheaf x))

theorem Bound.grows (h : Bound i A e T) (c : X.Coherent M) (s : X.supp M ⊆ T) : Grows A e (size i M) :=
  size_induction c .one (fun _ _ _ a b l => (a.mul b).mono l le_rfl) fun x m => (h x (s m)).shift

omit [X.Projective] in
theorem Cut.le (h : Cut x a ∅) (d) : size i (sheaf x) (d + a) ≤ size i (sheaf x) d :=
  let ⟨Q, _, s, h⟩ := h; ((h d).1 i).trans (mul_le_of_le_one_right' (size_null (Q.null_iff.2 (Set.subset_empty_iff.1 s))))

theorem Cut.step (h : Cut x a T) (b : Bound i A e T) : Step A e (size i (sheaf x)) a :=
  let ⟨_, c, s, h⟩ := h; ⟨_, (b.grows c s).shift a, fun d => (h d).1 i⟩

omit [X.Projective] in
theorem Cut.back₀ (h : Cut x a T) : Step A e (size 0 (sheaf x)) (-a) :=
  let ⟨_, _, _, h⟩ := h; ⟨1, .one, fun d => by simpa using (h d).2.1⟩

theorem Cut.back₁ (h : Cut x a T) (b : Bound 0 A e T) : Step A e (size 1 (sheaf x)) (-a) :=
  let ⟨_, c, s, h⟩ := h; ⟨_, b.grows c s, fun d => (h d).2.2⟩

end SteinbergForms.Leaf.Morse
