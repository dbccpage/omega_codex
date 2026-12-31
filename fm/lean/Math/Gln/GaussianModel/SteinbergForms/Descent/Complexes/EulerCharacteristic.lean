import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Operations
import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Classes

noncomputable section

namespace SteinbergForms.Descent.Cx
open GaussianFoundations Lin.Sub Filter

variable {Ω : Lin} {J α : Type} [Preorder J] {A E Q : Cx Ω J} {n m : ℤ} {j : J} {P : J → Class Ω}

abbrev sigma [Finite α] (E : α → Cx Ω J) : Cx Ω J where
  ι := Σ a, (E a).ι
  d := .sigma fun a => (E a).d
  sub n j := Lin.Sub.sigma fun a => (E a).sub n j
  dd x := by ext p; simp; exact congrFun ((E p.1).dd _) p.2
  mono _ _ _ l _ h := mem_sigma.2 fun a => (E a).mono _ l (mem_sigma.1 h a)
  d_mem h := by simpa using fun a => (E a).d_mem (mem_sigma.1 h a)
  bounded := (eventually_all.2 fun a => (E a).bounded).mono fun _ h _ => by ext; simp [h, funext_iff]

theorem In.sigma [Finite α] {E : α → Cx Ω J} (e : ∀ a, (E a).In P) : (sigma E).In P := fun n j => Class.sigma _ (e · n j)

variable (E m) in
abbrev trunc : Cx Ω J :=
  { E with
    sub n j := if n + 1 < m then E.sub n j else if n < m then E.cycles n j else ⊥
    mono n := by split; exact E.mono n; split; exacts [E.cycles_mono n, monotone_const]
    d_mem {n j x} h := by have := @E.d_mem n j x; split_ifs at h ⊢ <;> simp_all
    bounded := E.bounded.mono fun _ h _ => by simp [cycles, h] }

theorem mem_trunc {x} : x ∈ (E.trunc m).sub n j ↔ x ∈ E.sub n j ∧ (m ≤ n + 1 → E.d.app x = 0) ∧ (m ≤ n → x = 0) := by
  dsimp only; split_ifs <;> simp <;> grind [zero_mem]

variable (E m) in
@[simps] def ofTrunc : (E.trunc m).Hom E := ⟨1, by simp, fun h => by simpa using (mem_trunc.1 h).1⟩

theorem In.trunc (e : E.In P) (m) : (E.trunc m).In P := fun n j => by dsimp only; split_ifs; exacts [e n j, e.cycles n j, Class.bot _]

theorem cycles_trunc (l : n < m) : (E.trunc m).cycles n j = E.cycles n j := by ext; rw [mem_cycles, mem_trunc, mem_cycles]; grind

theorem bounds_trunc (l : n < m) : (E.trunc m).bounds n j = E.bounds n j := by simp [bounds, l]

variable [Ranked Ω]

@[simp] theorem h_sigma [Fintype α] (E : α → Cx Ω J) : (sigma E).h n j = ∑ a, (E a).h n j := by
  have c n : (sigma E).cycles n j = Lin.Sub.sigma fun a => (E a).cycles n j := by ext; rw [mem_cycles]; simp [funext_iff, forall_and, Sigma.forall]
  have e (E : Cx Ω J) : E.h n j = rk (E.cycles n j) + rk (E.cycles (n - 1) j) - rk (E.sub (n - 1) j) := by
    rw [h_eq, bounds, ← rk_exact E.d (E.sub (n - 1) j), cycles, cycles]; ring
  simp only [e]; rw [c, c]; simp [Finset.sum_add_distrib]

theorem h_trunc : (E.trunc m).h n j = if n < m then E.h n j else 0 := by
  split
  · rw [h, cycles_trunc ‹_›, bounds_trunc ‹_›, h]
  · exact (h_le_rk.trans (by simp [*, show ¬n + 1 < m by omega])).antisymm (h_nonneg ..)

theorem rank_ofTrunc : (E.ofTrunc m).rank n j = if n < m then E.h n j else 0 := by
  split
  · rw [Hom.rank, cycles_trunc ‹_›]; simp [h]
  · exact ((Hom.rank_le_source ..).trans (by rw [h_trunc]; simp [*])).antisymm (Hom.rank_nonneg ..)

theorem h_cone_ofTrunc : (E.ofTrunc m).cone.h n j = if n < m then 0 else E.h n j := by
  rw [Hom.h_cone, rank_ofTrunc, rank_ofTrunc, h_trunc]; split <;> simp

variable (E) in
theorem eventually_below : ∀ᶠ n in atBot, ∀ j, E.below n j = 0 :=
  (eventually_forall_le_atBot.2 (E.eventually_h.filter_mono atBot_le_cofinite)).mono fun n e j =>
    finsum_eq_zero_of_forall_eq_zero fun i => by rw [e _ (by omega), mul_zero]

variable (E n j) in
theorem below_succ : E.below (n + 1) j = E.h n j - E.below n j := by
  obtain ⟨m, z⟩ := eventually_atBot.1 (E.eventually_h.filter_mono atBot_le_cofinite)
  have e (n : ℤ) (k : ℕ) (l : n - m ≤ k) : E.below n j = ∑ i ∈ .range k, (-1) ^ i * E.h (n - 1 - i) j :=
    finsum_eq_sum_of_support_subset _ fun i s => by by_contra c; exact s (by simp at c; simp [z (n - 1 - i) (by omega)])
  rw [e n (n - m).toNat (by omega), e (n + 1) ((n - m).toNat + 1) (by omega), Finset.sum_range_succ']
  simp [pow_succ, sub_sub, add_comm, ← sub_eq_add_neg]

theorem eq_of_succ {f g : ℤ → ℝ} (z : f =ᶠ[atBot] g) (s : ∀ n, f n = g n → f (n + 1) = g (n + 1)) (n) : f n = g n := by
  obtain ⟨m, e, l⟩ := (z.and (eventually_le_atBot n)).exists
  exact Int.leInduction e (fun k _ => s k) n l

theorem Hom.below_cone (f : A.Hom E) (n j) : f.cone.below n j = E.below n j + A.below (n + 1) j - f.rank n j := by
  refine eq_of_succ (f := (f.cone.below · j)) (g := fun n => E.below n j + A.below (n + 1) j - f.rank n j) ?_ (fun n e => ?_) n
  · filter_upwards [f.cone.eventually_below, E.eventually_below, A.eventually_below, A.eventually_h.filter_mono atBot_le_cofinite] with n c e a z
    have := f.rank_le_source n j
    rw [z] at this; simp only [c, e, below_succ, a, z, this.antisymm (f.rank_nonneg n j)]; simp
  · linarith [f.cone.below_succ n j, E.below_succ n j, A.below_succ (n + 1) j, f.h_cone n j]

@[simp] theorem below_shift : (E.shift m).below n j = E.below (n + m) j := by simp only [below, h_shift, sub_add_eq_add_sub]

variable (E j) in
theorem eventually_below_eq : ∀ᶠ n in atTop, E.below n j = -(-1) ^ n * E.euler j := by
  have e n : (-1) ^ n * E.below n j = -∑ m ∈ (E.finite_h j).toFinset, if m < n then (-1) ^ m * E.h m j else 0 := by
    refine eq_of_succ (f := fun n => (-1) ^ n * E.below n j) (g := fun n => -∑ m ∈ _, if m < n then (-1) ^ m * E.h m j else 0) ?_ (fun n e => ?_) n
    · filter_upwards [E.eventually_below, (E.finite_h j).toFinset.eventually_all.2 fun m _ => eventually_le_atBot m] with n z l
      rw [z, Finset.sum_eq_zero fun m k => by simp [l m k]]; simp
    have s m : (if m < n + 1 then (-1) ^ m * E.h m j else 0) = (if m < n then (-1) ^ m * E.h m j else 0) + if m = n then (-1) ^ m * E.h m j else 0 := by grind
    simp only [s, Finset.sum_add_distrib, neg_add, ← e, below_succ]; simp [zpow_add_one₀]; split; exacts [by simp [‹E.h n j = 0›], by ring]
  filter_upwards [(E.finite_h j).toFinset.eventually_all.2 fun m _ => eventually_gt_atTop m] with n l
  rw [euler, finsum_eq_sum_of_support_subset (s := (E.finite_h j).toFinset) _ (by simp), neg_mul_comm, ← Finset.sum_ite_of_true l _ fun _ => 0, ← e,
    ← mul_assoc, ← mul_zpow]; simp

theorem Hom.euler_cone (f : A.Hom E) (j) : f.cone.euler j = E.euler j - A.euler j := by
  obtain ⟨n, c, e, a, z⟩ := ((f.cone.eventually_below_eq j).and ((E.eventually_below_eq j).and ((A.eventually_below_eq j).and
    (A.eventually_h.filter_mono atTop_le_cofinite)))).exists
  refine mul_left_cancel₀ (zpow_ne_zero n (by simp : (-1 : ℝ) ≠ 0)) ?_
  linarith [f.below_cone n j, A.below_succ n j, z j, f.rank_le_source n j, f.rank_nonneg n j]

variable (E) in
abbrev pad : Cx Ω J := Hom.cone (A := { E with sub _ _ := ⊥, mono _ := monotone_const, d_mem := by simp, bounded := by simp }) (E := E) ⟨1, by simp, by simp⟩

theorem cl_eq_of_bijective (a : A.In P) (e : E.In P) (f : Mat A.ι E.ι) (comm : ∀ {n j x}, x ∈ A.sub n j → E.d.app (f.app x) = f.app (A.d.app x))
    (image : ∀ n j, (A.sub n j).map f = E.sub n j) (inj : ∀ {n j x}, x ∈ A.sub n j → f.app x = 0 → x = 0) : cl P A = cl P E := by
  have p : E.pad.In P := In.cone (fun _ _ => Class.bot _) e _
  have m {n j x} (h : x ∈ A.sub n j) : f.app x ∈ E.sub n j := image n j ▸ ⟨x, h, rfl⟩
  rw [(Hom.isQuasi_inr _ fun _ _ => (h_le_rk.trans (by simp)).antisymm (h_nonneg ..)).cl_eq e p]
  refine Hom.IsQuasi.cl_eq (f := ⟨.pair (f.comp A.d - E.d.comp f) f, fun x => by simp [← Pi.sub_def], fun h => by simp [comm h, m h, Pi.zero_def]⟩)
    ⟨fun n j y h => ?_, fun n j x ⟨h, y, k, d⟩ => ?_⟩ a p
  · obtain ⟨z, s⟩ := mem_prod.1 h.1
    rw [← image] at s; obtain ⟨x, k, s⟩ := s
    have z := Lin.Sub.mem_bot.1 z
    have d := congrArg (· ∘ Sum.inr) (mem_cycles.1 h).2
    refine Lin.Sub.mem_sup.2 ⟨_, ⟨x, mem_cycles.2 ⟨k, inj (A.d_mem k) (by simpa [z, ← s, comm k] using d)⟩, rfl⟩, 0, zero_mem _, ?_⟩
    ext (i | i); exacts [by simpa [comm k] using (congrFun z i).symm, by simpa using congrFun s i]
  obtain ⟨z, s⟩ := mem_prod.1 k
  rw [← image] at s; obtain ⟨u, k, s⟩ := s
  have d := congrArg (· ∘ Sum.inr) d
  exact ⟨u, k, sub_eq_zero.1 (inj (sub_mem (d_mem_pred k) h.1) (by simpa [Lin.Sub.mem_bot.1 z, ← s, comm k, sub_eq_zero] using d))⟩

omit [Ranked Ω] in
theorem In.mul (a : A.In P) (e : E.In P) : (A.mul E).In P := E.oper.isIn_act (fun j => Class.pi _ fun _ => e _ j) fun n _ j => a n j

omit [Ranked Ω] in
theorem In.one : (one Ω J).In P := fun _ _ => by dsimp only; split <;> in_class

theorem cl_one_mul (e : E.In P) : cl P ((one Ω J).mul E) = cl P E := by
  let f : Mat (Unit × E.degrees × E.ι) E.ι := ∑ n : E.degrees, .pull ((), n, ·)
  have mem {n j x} : x ∈ ((one Ω J).mul E).sub n j ↔ ∃ y ∈ E.sub n j, x = fun p => if p.2.1.1 = n then y p.2.2 else 0 := by
    rw [Oper.mem_apply]; constructor
    · refine fun ⟨s, z⟩ => ⟨E.at' (fun p => x ((), p)) n, ?_, funext fun p => ?_⟩
      · unfold at'; split; exacts [Lin.Sub.mem_pi.1 (s ()) ⟨_, ‹_›⟩, zero_mem _]
      split
      · subst n; simp [at']
      · have := z p.2; simp [sub_eq_zero, Ne.symm ‹_›] at this; exact congrFun this ()
    rintro ⟨y, h, rfl⟩
    refine ⟨fun _ => Lin.Sub.mem_pi.2 fun m => ?_, fun p => ?_⟩
    · by_cases c : m.1 = n <;> simp [c, h]
    · by_cases c : p.1.1 = n <;> simp [c]
  have val {n j y} (h : y ∈ E.sub n j) : f.app (fun p => if p.2.1.1 = n then y p.2.2 else 0) = y := by
    ext i; by_cases m : n ∈ E.degrees
    · simpa [f] using (Finset.sum_attach E.degrees fun m => if m = n then y i else 0).trans (by simp [m])
    · simp [E.eq_zero_of_notMem h m]
  refine cl_eq_of_bijective (In.one.mul e) e f (fun {n j x} h => ?_) (fun n j => le_antisymm ?_ fun y h => ⟨_, mem.2 ⟨y, h, rfl⟩, val h⟩) fun h z => ?_
  · obtain ⟨y, k, rfl⟩ := mem.1 h
    rw [val k, ← val (E.d_mem k), FreeIntComplex.total_app]; congr 1; ext p
    beta_reduce; rw [ambient_differential_apply]; simp only [at', ← sub_eq_iff_eq_add]; by_cases c : p.2.1.1 - 1 = n <;> simp only [c]
    · by_cases m : n ∈ E.degrees; exacts [by simp [m], by simp [E.eq_zero_of_notMem k m, m]]
    · simp [← Pi.zero_def]
  · rintro _ ⟨x, h, rfl⟩; obtain ⟨y, k, rfl⟩ := mem.1 h; rwa [val k]
  · obtain ⟨y, k, rfl⟩ := mem.1 h; rw [val k] at z; ext; simp [z]

end SteinbergForms.Descent.Cx
