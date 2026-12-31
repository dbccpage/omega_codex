import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Defs

noncomputable section

namespace SteinbergForms.Descent.Cx
open GaussianFoundations Lin.Sub Filter

variable {Ω Ω' : Lin} {J J' : Type} [Preorder J] [Preorder J'] {A B E Q : Cx Ω J} {n : ℤ} {j : J} {P : J → Class Ω}

@[simp] theorem mem_cycles {x} : x ∈ E.cycles n j ↔ x ∈ E.sub n j ∧ E.d.app x = 0 := by simp [cycles]

theorem mem_bounds {x} : x ∈ E.bounds n j ↔ ∃ y ∈ E.sub (n - 1) j, E.d.app y = x := Lin.Sub.mem_map

theorem bounds_succ : E.bounds (n + 1) j = (E.sub n j).map E.d := by simp [bounds]

theorem d_mem_pred {x} (h : x ∈ E.sub (n - 1) j) : E.d.app x ∈ E.sub n j := by simpa using E.d_mem h

variable (E n j) in
theorem bounds_le : E.bounds n j ≤ E.cycles n j := by rintro _ ⟨y, h, rfl⟩; simpa using d_mem_pred h

variable (E n) in
theorem cycles_mono : Monotone (E.cycles n) := fun _ _ l => inf_le_inf_right _ (E.mono n l)

variable (E n) in
theorem bounds_mono : Monotone (E.bounds n) := fun _ _ l => Lin.Sub.map_mono _ (E.mono _ l)

theorem In.zero : (zero Ω J).In P := fun _ _ => by simpa using Class.bot _

theorem In.shift (e : E.In P) (m : ℤ := 1) : (E.shift m).In P := fun _ _ => e _ _

theorem In.cone (a : A.In P) (e : E.In P) (f : A.Hom E) : f.cone.In P := fun _ _ => Class.prod _ (a _ _) (e _ _)

theorem In.mono {P' : J → Class Ω} (e : E.In P) (l : ∀ j, P j ≤ P' j) : E.In P' := fun n j => l j (e n j)

theorem In.cycles (e : E.In P) (n j) : P j (E.cycles n j) := Class.inf _ (e n j) (Class.comap _ (Class.bot _))

theorem In.bounds (e : E.In P) (n j) : P j (E.bounds n j) := Class.map _ (e _ j)

namespace Hom

variable (f : A.Hom E) (g : E.Hom Q)

theorem map_cycles (n j) : (A.cycles n j).map f.mat ≤ E.cycles n j := by
  rintro _ ⟨x, h, rfl⟩; simp [f.mem h.1, f.comm, (mem_cycles.1 h).2]

theorem map_bounds (n j) : (A.bounds n j).map f.mat ≤ E.bounds n j := by
  rintro _ ⟨_, ⟨x, h, rfl⟩, rfl⟩; exact ⟨_, f.mem h, f.comm x⟩

theorem cone_d {M : Type} [AddCommGroup M] (x : A.ι ⊕ E.ι → M) :
    f.cone.d.app x = Sum.elim (-A.d.app fun i => x (.inl i)) (f.mat.app (fun i => x (.inl i)) + E.d.app fun i => x (.inr i)) := by simp

@[simps] def inr : E.Hom f.cone := ⟨.inr, fun x => by simp, by simp⟩

@[simps] def fst : f.cone.Hom A.shift := ⟨.fst, fun x => by ext; simp, fun h => by simpa using (mem_prod.1 h).1⟩

abbrev fibre : Cx Ω J := f.cone.shift (-1)

@[simps] def ofFibre : f.fibre.Hom A := ⟨.fst, fun x => by ext; simp, fun h => by simpa using (mem_prod.1 h).1⟩

@[simps] def shift (m : ℤ := 1) : (A.shift m).Hom (E.shift m) := ⟨f.mat, by simp [f.comm], f.mem⟩

@[simps] def comap (u : J' → J) (m : Monotone u) : (A.comap u m).Hom (E.comap u m) := ⟨f.mat, f.comm, f.mem⟩

@[simps] def cut (X : Ω.Sub Unit) : (A.cut X).Hom (E.cut X) := ⟨f.mat, f.comm, fun h => ⟨f.mem h.1, app_mem_pow _ h.2⟩⟩

@[simps] def map (φ : GaussianFoundations.Hom Ω Ω') : (A.map φ).Hom (E.map φ) := ⟨f.mat, f.comm, fun h => φ.le_comap (f := f.mat) (fun _ => f.mem) h⟩

@[simps] def coneMap (f' : B.Hom Q) (a : A.Hom B) (b : E.Hom Q)
    (e : ∀ {M : Type} [AddCommGroup M] (x : A.ι → M), f'.mat.app (a.mat.app x) = b.mat.app (f.mat.app x)) : f.cone.Hom f'.cone where
  mat := .pair (a.mat.comp .fst) (b.mat.comp .snd)
  comm x := by simp [← Pi.neg_def, ← Pi.add_def, a.comm, b.comm, e]
  mem h := by simpa using ⟨a.mem (mem_prod.1 h).1, b.mem (mem_prod.1 h).2⟩

@[simps] def desc (s : Mat A.ι Q.ι) (m : ∀ {n j x}, x ∈ A.sub (n + 1) j → s.app x ∈ Q.sub n j)
    (e : ∀ {M : Type} [AddCommGroup M] (x : A.ι → M), g.mat.app (f.mat.app x) = Q.d.app (s.app x) + s.app (A.d.app x)) : f.cone.Hom Q where
  mat := s.comp .fst + g.mat.comp .snd
  comm x := by simp [← Pi.neg_def, ← Pi.add_def, g.comm, e]; abel
  mem h := by simpa using add_mem (m (mem_prod.1 h).1) (g.mem (mem_prod.1 h).2)

structure IsQuasi : Prop where
  surj (n : ℤ) (j : J) : E.cycles n j ≤ (A.cycles n j).map f.mat ⊔ E.bounds n j
  inj (n : ℤ) (j : J) : A.cycles n j ⊓ (E.bounds n j).comap f.mat ≤ A.bounds n j

theorem IsQuasi.of_inverse {f : A.Hom E} (g : E.Hom A) (l : ∀ n j, ∀ x ∈ A.cycles n j, g.mat.app (f.mat.app x) - x ∈ A.bounds n j)
    (r : ∀ n j, ∀ x ∈ E.cycles n j, x - f.mat.app (g.mat.app x) ∈ E.bounds n j) : f.IsQuasi where
  surj n j x h := Lin.Sub.mem_sup.2 ⟨_, ⟨_, g.map_cycles n j ⟨x, h, rfl⟩, rfl⟩, _, r n j x h, by simp⟩
  inj n j x h := by simpa using sub_mem (g.map_bounds n j ⟨_, h.2, rfl⟩) (l n j x h.1)

theorem IsQuasi.of_iso {f : A.Hom E} (g : Mat E.ι A.ι) (l : ∀ x : A.ι → Ω.M, g.app (f.mat.app x) = x) (r : ∀ x : E.ι → Ω.M, f.mat.app (g.app x) = x)
    (m : ∀ {n j x}, x ∈ E.sub n j → g.app x ∈ A.sub n j) : f.IsQuasi := by
  have c (x : E.ι → Ω.M) : A.d.app (g.app x) = g.app (E.d.app x) := by rw [← l (A.d.app _), ← f.comm, r]
  refine ⟨fun n j x h => le_sup_left (a := (A.cycles n j).map f.mat) ⟨_, ?_, r x⟩, fun n j x ⟨_, y, h, e⟩ => ⟨_, m h, by rw [c, e, l]⟩⟩
  simp [m h.1, c, (mem_cycles.1 h).2]

end Hom

variable [Ranked Ω] [Ranked Ω']

variable (E n j) in
theorem h_eq : E.h n j = rk (E.cycles n j) - rk (E.bounds n j) := by rw [h, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (E.bounds_le n j)]

variable (E n j) in
theorem h_nonneg : 0 ≤ E.h n j := exc_nonneg ..

variable (E n j) in
theorem h_eq_sub : E.h n j = rk (E.sub n j) - rk (E.bounds (n + 1) j) - rk (E.bounds n j) := by
  rw [h_eq, bounds_succ, cycles, ← rk_exact E.d (E.sub n j)]; ring

theorem h_le_rk : E.h n j ≤ rk (E.sub n j) := by rw [h_eq_sub]; linarith [rk_nonneg (E.bounds (n + 1) j), rk_nonneg (E.bounds n j)]

variable (E) in
theorem eventually_h : ∀ᶠ n in cofinite, ∀ j, E.h n j = 0 := E.bounded.mono fun n e j => (h_le_rk.trans (by simp [e])).antisymm (E.h_nonneg n j)

variable (E j) in
theorem finite_h : (Function.support (E.h · j)).Finite := E.eventually_h.mono fun _ e => e j

@[simp] theorem h_zero : (zero Ω J).h n j = 0 := (h_le_rk.trans (by simp)).antisymm (h_nonneg ..)

omit [Ranked Ω] in
@[simp] theorem cycles_shift (m) : (E.shift m).cycles n j = E.cycles (n + m) j := by ext; simp

omit [Ranked Ω] in
@[simp] theorem bounds_shift (m) : (E.shift m).bounds n j = E.bounds (n + m) j := by
  ext; simp only [mem_bounds, sub_add_eq_add_sub]; constructor <;> rintro ⟨y, h, rfl⟩ <;> exact ⟨-y, by simpa, by simp⟩

@[simp] theorem h_shift (m) : (E.shift m).h n j = E.h (n + m) j := by simp only [h, cycles_shift, bounds_shift]

@[simp] theorem h_comap (u : J' → J) (m i) : (E.comap u m).h n i = E.h n (u i) := rfl

@[simp] theorem h_map (e : Emb Ω Ω') : (E.map e.toHom).h n j = E.h n j := by
  rw [h, h, ← e.excess_hom_eq]; simp only [cycles, bounds, GaussianFoundations.Hom.map_inf, GaussianFoundations.Hom.map_map, GaussianFoundations.Hom.map_comap, Lax.map_bot]

variable (E j) in
theorem size_nonneg : 0 ≤ E.size j := finsum_nonneg (E.h_nonneg · j)

theorem h_le_size : E.h n j ≤ E.size j := single_le_finsum n (E.finite_h j) (E.h_nonneg · j)

@[simp] theorem size_shift (m) : (E.shift m).size j = E.size j := by simpa only [size, h_shift, Equiv.coe_addRight] using finsum_comp_equiv (.addRight m) (f := (E.h · j))

@[simp] theorem size_map (e : Emb Ω Ω') : (E.map e.toHom).size j = E.size j := by simp only [size, h_map]

namespace Hom

variable (f : A.Hom E) (g : E.Hom Q) (n j)

theorem rank_eq_sup : f.rank n j = rk ((A.cycles n j).map f.mat ⊔ E.bounds n j) - rk (E.bounds n j) := by
  rw [rank, excess_eq_rank_sub_rank_inf₂]; linarith [rk_sup_add_inf ((A.cycles n j).map f.mat) (E.bounds n j)]

theorem rank_eq_inf : f.rank n j = rk (A.cycles n j) - rk (A.cycles n j ⊓ (E.bounds n j).comap f.mat) := by
  rw [rank, excess_eq_rank_sub_rank_inf₂, ← rk_exact f.mat (A.cycles n j), ← rk_exact f.mat (_ ⊓ Lin.Sub.comap _ (E.bounds n j)), map_inf_comap, inf_assoc,
    inf_eq_right.2 (Lin.Sub.comap_mono f.mat (bot_le (a := E.bounds n j)))]; ring

theorem rank_nonneg : 0 ≤ f.rank n j := exc_nonneg ..

theorem rank_le_target : f.rank n j ≤ E.h n j := by rw [rank, h]; gcongr; exact f.map_cycles n j

omit [Ranked Ω] in
theorem bounds_le_inf : A.bounds n j ≤ A.cycles n j ⊓ (E.bounds n j).comap f.mat := le_inf (A.bounds_le n j) (map_le_iff.1 (f.map_bounds n j))

theorem rank_le_source : f.rank n j ≤ A.h n j := by rw [rank_eq_inf, h_eq]; gcongr; exact f.bounds_le_inf n j

theorem rank_comp_le_left : (g.comp f).rank n j ≤ g.rank n j := by
  rw [rank, rank, comp_mat, ← Lin.Sub.map_map]; gcongr; exact f.map_cycles n j

theorem rank_comp_le_right : (g.comp f).rank n j ≤ f.rank n j := by
  rw [rank_eq_inf, rank_eq_inf, comp_mat, ← Lin.Sub.comap_comap]; gcongr; exact map_le_iff.1 (g.map_bounds n j)

@[simp] theorem rank_id : (Hom.id E).rank n j = E.h n j := by simp [rank, h]

@[simp] theorem rank_shift (m) : (f.shift m).rank n j = f.rank (n + m) j := by simp only [rank, cycles_shift, bounds_shift, shift_mat]

theorem rk_bounds_cone : rk (f.cone.bounds n j) = rk (A.bounds (n + 1) j) + rk (E.bounds n j) + f.rank n j := by
  have a : (f.cone.bounds n j).map .fst = A.bounds (n + 1) j := by
    ext x; simp only [Lin.Sub.mem_map, mem_bounds, sub_add_cancel, add_sub_cancel_right]; constructor
    · rintro ⟨_, ⟨y, h, rfl⟩, rfl⟩; exact ⟨-fun i => y (.inl i), by simpa using (mem_prod.1 h).1, by simp [← Pi.neg_def]⟩
    · rintro ⟨y, h, rfl⟩; exact ⟨_, ⟨Sum.elim (-y) 0, by simpa [← Pi.neg_def], rfl⟩, by simp [← Pi.neg_def]⟩
  have b : f.cone.bounds n j ⊓ ker .fst = ((A.cycles n j).map f.mat ⊔ E.bounds n j).map .inr := by
    apply le_antisymm
    · rintro _ ⟨⟨y, h, rfl⟩, k⟩
      have k : A.d.app (fun i => y (.inl i)) = 0 := by simpa [← Pi.neg_def] using k
      have h := mem_prod.1 h
      exact ⟨_, Lin.Sub.mem_sup.2 ⟨_, ⟨_, mem_cycles.2 ⟨by simpa using h.1, k⟩, rfl⟩, _, ⟨_, h.2, rfl⟩, rfl⟩, by simp [k]⟩
    · rintro _ ⟨_, s, rfl⟩
      obtain ⟨_, ⟨x, h, rfl⟩, _, ⟨y, m, rfl⟩, rfl⟩ := Lin.Sub.mem_sup.1 s
      exact ⟨⟨Sum.elim x y, by simpa using ⟨h.1, m⟩, by simp [(mem_cycles.1 h).2]⟩, by simp [← Pi.zero_def]⟩
  rw [← rk_exact .fst (f.cone.bounds n j), a, b, rk_map_eq fun x _ h => by simpa [funext_iff] using h, rank_eq_sup]; ring

theorem h_cone : f.cone.h n j = E.h n j - f.rank n j + (A.h (n + 1) j - f.rank (n + 1) j) := by
  simp only [h_eq_sub]; rw [rk_bounds_cone, rk_bounds_cone, rk_prod]; ring

theorem h_cone_le : f.cone.h n j ≤ E.h n j + A.h (n + 1) j := by linarith [f.h_cone n j, f.rank_nonneg n j, f.rank_nonneg (n + 1) j]

theorem h_le : E.h n j ≤ A.h n j + f.cone.h n j := by linarith [f.h_cone n j, f.rank_le_source n j, f.rank_le_source (n + 1) j]

theorem h_source_le : A.h (n + 1) j ≤ E.h (n + 1) j + f.cone.h n j := by linarith [f.h_cone n j, f.rank_le_target n j, f.rank_le_target (n + 1) j]

theorem size_cone_le : f.cone.size j ≤ A.size j + E.size j := by
  rw [← size_shift (E := A) 1, size, size, size, ← finsum_add_distrib (finite_h _ j) (finite_h _ j)]
  exact finsum_le_finsum (finite_h _ j) (((finite_h _ j).union (finite_h _ j)).subset (Function.support_add ..)) fun n => by
    simpa only [h_shift, add_comm] using f.h_cone_le n j

variable {f g n j}

theorem isQuasi_iff_rank : f.IsQuasi ↔ ∀ n j, f.rank n j = E.h n j ∧ f.rank n j = A.h n j := by
  have a n j : E.cycles n j ≤ (A.cycles n j).map f.mat ⊔ E.bounds n j ↔ f.rank n j = E.h n j := by
    have l := sup_le (f.map_cycles n j) (E.bounds_le n j)
    rw [rank_eq_sup, h_eq, sub_left_inj]; exact ⟨fun k => congrArg _ (l.antisymm k), fun e => (eq_of_le_of_rk_le l e.ge).ge⟩
  have b n j : A.cycles n j ⊓ (E.bounds n j).comap f.mat ≤ A.bounds n j ↔ f.rank n j = A.h n j := by
    have l := f.bounds_le_inf n j
    rw [rank_eq_inf, h_eq, sub_right_inj]; exact ⟨fun k => congrArg _ (k.antisymm l), fun e => (eq_of_le_of_rk_le l e.le).ge⟩
  simp only [← a, ← b]; exact ⟨fun q n j => ⟨q.1 n j, q.2 n j⟩, fun q => ⟨fun n j => (q n j).1, fun n j => (q n j).2⟩⟩

theorem isQuasi_iff : f.IsQuasi ↔ ∀ n j, f.cone.h n j = 0 := by
  simp only [isQuasi_iff_rank, h_cone]
  refine ⟨fun q n j => by linarith [(q n j).1, (q (n + 1) j).2], fun q n j => ⟨by linarith [q n j, f.rank_le_target n j, f.rank_le_source (n + 1) j], ?_⟩⟩
  have := q (n - 1) j; rw [sub_add_cancel] at this; linarith [f.rank_le_target (n - 1) j, f.rank_le_source n j]

theorem IsQuasi.h_eq (q : f.IsQuasi) : A.h = E.h := funext₂ fun n j => (isQuasi_iff_rank.1 q n j).2.symm.trans (isQuasi_iff_rank.1 q n j).1

theorem IsQuasi.shift (q : f.IsQuasi) (m) : (f.shift m).IsQuasi := by
  simpa only [isQuasi_iff_rank, rank_shift, h_shift] using fun n => isQuasi_iff_rank.1 q (n + m)

omit [Ranked Ω] in
theorem IsQuasi.comap (q : f.IsQuasi) (u : J' → J) (m) : (f.comap u m).IsQuasi := ⟨fun n _ => q.1 n _, fun n _ => q.2 n _⟩

theorem IsQuasi.id : (Hom.id E).IsQuasi := by simp [isQuasi_iff_rank]

variable (f) (f' : B.Hom Q) (a : A.Hom B) (b : E.Hom Q)
  (e : ∀ {M : Type} [AddCommGroup M] (x : A.ι → M), f'.mat.app (a.mat.app x) = b.mat.app (f.mat.app x))

def transpose : (f.coneMap f' a b e).cone.Hom (a.coneMap b f f' fun x => (e x).symm).cone where
  mat := .pair (.pair (-.pull (.inl ∘ .inl)) (.pull (.inr ∘ .inl))) (.pull (Sum.map .inr .inr))
  comm x := by ext ((i | i) | i | i) <;> simp [← Pi.neg_def] <;> abel
  mem h := by simp_all [← Pi.neg_def]

omit [Ranked Ω] in
theorem isQuasi_transpose : (f.transpose f' a b e).IsQuasi :=
  .of_iso (a.transpose b f f' fun x => (e x).symm).mat (fun x => by ext ((i | i) | i | i) <;> simp [transpose])
    (fun x => by ext ((i | i) | i | i) <;> simp [transpose]) (a.transpose b f f' fun x => (e x).symm).mem

variable {a b} in
theorem IsQuasi.coneMap (p : a.IsQuasi) (q : b.IsQuasi) (e) : (f.coneMap f' a b e).IsQuasi := isQuasi_iff.2 fun n j => by
  rw [(f.isQuasi_transpose f' a b e).h_eq]
  exact ((h_cone_le ..).trans (by simp [isQuasi_iff.1 p, isQuasi_iff.1 q])).antisymm (h_nonneg ..)

@[simps] def rotate : f.inr.cone.Hom A.shift := ⟨.pull (.inr ∘ .inl), fun x => by ext; simp, fun h => by simp_all⟩

omit [Ranked Ω] in
theorem isQuasi_rotate : f.rotate.IsQuasi := by
  refine .of_inverse ⟨.pair (-f.mat) .inl, fun x => by ext (i | i | i) <;> simp [← Pi.neg_def, f.comm], fun h => by
    simpa [← Pi.neg_def] using ⟨f.mem h, h⟩⟩ 
      (fun n j x h => ⟨Sum.elim (-fun i => x (.inr (.inr i))) 0, by simpa [← Pi.neg_def] using (mem_prod.1 (mem_prod.1 h.1).2).2, ?_⟩) (by simp)
  have k i := congrFun (mem_cycles.1 h).2 (.inr (.inr i))
  ext (i | i | i) <;> simp [← Pi.neg_def] at k ⊢
  linear_combination (norm := abel) k i

@[simps] def fibreConeHom : f.ofFibre.cone.Hom E :=
  ⟨f.mat.comp .snd - .pull (.inl ∘ .inr), fun x => by simp [← Pi.add_def, ← Pi.neg_def, f.comm], fun h => by
    simp at h; simpa using sub_mem (f.mem h.2) h.1.2⟩

omit [Ranked Ω] in
theorem isQuasi_fibreConeHom : f.fibreConeHom.IsQuasi := by
  refine .of_inverse ⟨.pair (-.inr) 0, fun x => by ext ((i | i) | i) <;> simp [← Pi.neg_def], fun h => by simpa [← Pi.neg_def]⟩
    (fun n j x h => ⟨Sum.elim (Sum.elim (-fun i => x (.inr i)) 0) 0, by simpa [← Pi.neg_def] using (mem_prod.1 h.1).2, ?_⟩) (by simp [← Pi.neg_def])
  have k i := congrFun (mem_cycles.1 h).2 (.inr i)
  ext ((i | i) | i) <;> simp [← Pi.neg_def] at k ⊢
  linear_combination (norm := abel) k i

theorem isQuasi_inr (z : ∀ n j, A.h n j = 0) : f.inr.IsQuasi := isQuasi_iff.2 fun n j => by rw [f.isQuasi_rotate.h_eq, h_shift, z]

end Hom

end SteinbergForms.Descent.Cx
