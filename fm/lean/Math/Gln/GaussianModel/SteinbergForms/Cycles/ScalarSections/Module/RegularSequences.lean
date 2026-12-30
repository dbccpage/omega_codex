import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.GenericInjectivity

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Submodule Function Filter MulOpposite
open SteinbergRankThree (Bop)
open scoped ENNReal Finset

variable {K : Lin} [Tensor K] [ValuedField K] {M Λ I J : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup Λ] [PartialOrder Λ]

theorem le_multiCubeCohomologyDim_zero [LinearOrder I] {y : I → Endo K M} {A B} (a : IsCube y A) (b : IsCube y B) :
    quot (A ∅ ⊓ ⨅ i, comap (y i) (B {i})) (B ∅) ≤ multiCubeCohomologyDim 1 (fun i _ => y i) A B 0 := by
  rw [← multiCubeCohomologyDim_one a b]
  refine quot_le_of_injective (.single _ (fun _ => M) ∅) (fun x m => ⟨fun s _ => ?_, fun s e => ?_⟩) fun x _ m => ?_
  · by_cases h : s = ∅ <;> simp [h, (mem_inf.1 m).1]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (by simpa using e); simpa using (mem_iInf _).1 m.2 i
  · obtain ⟨_, -, m⟩ := mem_sup_map.1 m; simpa using m ∅

def Mod.size (N : Mod K M Λ) (w : Λ) : ℝ := (quot (N.A w) (N.B w)).toReal

omit [AddCommGroup Λ] [PartialOrder Λ] in
theorem Mod.size_nonneg (N : Mod K M Λ) (w) : 0 ≤ N.size w := ENNReal.toReal_nonneg

namespace Cox

variable (C : Cox K M Λ) (N : Mod K M Λ)

structure Good : Prop extends C.IsMod N where
  upper : IsUpperSet N.dom
  exact {n v w} {q : Fin n → C.R} : C.IsNet v q → w ∈ N.dom →
    ∀ k, multiCubeCohomologyDim 1 (fun c _ => C.act (q c)) (fun s => N.A (w + ∑ _ ∈ s, v)) (fun s => N.B (w + ∑ _ ∈ s, v)) k = 0

def cut (v : Λ) (a : C.R) : Mod K M Λ := ⟨N.A, fun w => fullHull (N.B w ⊔ map (C.act a) (N.A (w - v))), {w | w - v ∈ N.dom}⟩

def cuts (v : J → Λ) (x : J → C.R) (u : Finset J) : Mod K M Λ :=
  ⟨N.A, fun w => fullHull (N.B w ⊔ ⨆ j ∈ u, map (C.act (x j)) (N.A (w - v j))), {w | w - ∑ j ∈ u, v j ∈ N.dom}⟩

structure Reg (v : Λ) (a : C.R) : Prop where
  deg : C.Deg v a
  inj {w} : w ∈ N.dom → C.Inj N v a w

def Regular (v : J → Λ) (x : J → C.R) (e : Finset J) : Prop := ∀ u ⊆ e, ∀ j ∈ e, j ∉ u → C.Reg (C.cuts N v x u) (v j) (x j)

def Free (P : Set C.R) (v : Λ) : Prop :=
  ∀ S : Set (Mod K M Λ × Λ), S.Countable → (∀ p ∈ S, C.Good p.1 ∧ p.2 ∈ p.1.dom) → ∃ a ∈ P, C.Deg v a ∧ ∀ p ∈ S, C.Inj p.1 v a p.2

class Ample : Prop where
  out : ∃ W : ℕ → Λ, ∀ w, ∃ n, C.Free .univ (W n - w)

variable {C N} {v w u : Λ} {a b : C.R}

theorem cuts_cons [DecidableEq J] {v x} {j : J} {u} (n : j ∉ u) : C.cuts N v x (insert j u) = C.cut (C.cuts N v x u) (v j) (x j) :=
  by simp only [cuts, cut, hull_sup, Finset.iSup_insert, Finset.sum_insert n, sub_sub, Set.mem_ofPred_eq, sup_assoc, sup_comm (Submodule.map ..)]

theorem IsMod.cuts_empty (h : C.IsMod N) (v : J → Λ) (x) : C.cuts N v x ∅ = N := by
  simp [cuts, (hull_le (h.full _) le_rfl).antisymm (le_hull _)]

theorem Acts.stable [LinearOrder I] {A} (h : C.Acts A) {v : I → Λ} {x : I → ℕ → C.R} (d : ∀ i c, C.Deg (v i) (x i c)) (w) :
    Stable (fun i c => C.act (x i c)) fun s => A (w + ∑ i ∈ s, v i) :=
  ⟨fun _ _ _ _ _ => (Commute.all ..).map _, fun c n m => by rw [Finset.sum_insert n, add_comm (v _), ← add_assoc]; exact h (d _ c) m⟩

theorem Acts.cube [LinearOrder I] {A} (h : C.Acts A) {v : I → Λ} {y : I → C.R} (d : ∀ i, C.Deg (v i) (y i)) (w) :
    IsCube (C.act <| y ·) fun s => A (w + ∑ i ∈ s, v i) := ⟨fun _ _ => (Commute.all ..).map _, (h.stable (x := fun i _ => y i) (fun i _ => d i) w).mem 0⟩

theorem IsMod.cut (h : C.IsMod N) (v a) : C.IsMod (C.cut N v a) := ⟨h.top, .hull fun u b w s d m => by
  obtain ⟨x, p, q⟩ := mem_sup_map.1 m
  exact mem_sup_map.2 ⟨_, sub_add_eq_add_sub w v u ▸ h.top d p, by rw [act_comm, ← map_sub]; exact h.bot d q⟩, fun _ => full_fullHull _, h.finite, h.unit⟩

theorem IsMod.ofReal_size (h : C.IsMod N) (w) : .ofReal (N.size w) = quot (N.A w) (N.B w) := ENNReal.ofReal_toReal (dim_map_ne_top (h.finite w) _)

theorem IsMod.layer (h : C.IsMod N) (N' : Mod K M Λ) (e : N'.A = N.A) (l : N.B w ≤ N'.B w) : .ofReal (N.size w - N'.size w) = quot (N.A w ⊓ N'.B w) (N.B w) := by
  have k : quot (N.A w) (N'.B w) ≠ ⊤ := dim_map_ne_top (h.finite w) _
  rw [ENNReal.ofReal_sub _ (N'.size_nonneg w), h.ofReal_size, Mod.size, e, ENNReal.ofReal_toReal k]
  exact ENNReal.sub_eq_of_eq_add_rev k (quot_add _ l).symm

theorem Reg.size_cut (r : C.Reg N v a) (h : C.IsMod N) (m : w ∈ N.dom) : (C.cut N v a).size (w + v) + N.size w = N.size (w + v) := by
  have e := IsIso.quot_eq (f := C.act a) (A := N.A w) (B := N.B w) (A' := N.A (w + v) ⊓ (N.B (w + v) ⊔ map (C.act a) (N.A w))) (B' := N.B (w + v))
    ⟨fun k => ⟨h.top r.deg k, mem_sup_right (mem_map_of_mem k)⟩, fun k => ⟨r.inj m _ k, fun b => h.bot r.deg b⟩, fun _ k => mem_sup_map.1 k.2⟩
  refine (ENNReal.toReal_add (dim_map_ne_top (h.finite _) _) (dim_map_ne_top (h.finite _) _)).symm.trans (congrArg _ ?_)
  change quot _ (fullHull _) + quot _ _ = _
  rw [quot_hull, add_sub_cancel_right, e]; exact quot_add _ le_sup_left

theorem Reg.colon (r : C.Reg N v a) (s : C.Reg (C.cut N v a) u b) (h : C.IsMod N) (m : w - u ∈ N.dom) (l : w ∈ N.dom) : C.Inj (C.cut N u b) v a w :=
  fun _ => mem_of_hull (full_fullHull _) fun x p q => by
    obtain ⟨y, i, e⟩ := mem_sup_map.1 q
    have k := s.inj (w := w + v - u) (by simpa [Cox.cut, sub_right_comm _ u] using m) y i
      (le_hull _ (mem_sup_map.2 ⟨x, by simpa using! p, by simpa using neg_mem e⟩))
    refine (mem_hull.1 k).mono fun d k => ?_
    obtain ⟨z, j, f⟩ := mem_sup_map.1 k
    rw [sub_right_comm, add_sub_cancel_right] at j
    exact mem_sup_map.2 ⟨z, j, r.inj l _ (sub_mem (Submodule.smul_mem _ _ p) (by simpa using h.top s.deg j)) (by
      have k := add_mem (Submodule.smul_mem _ (op d) e) (sub_add_cancel (w + v) u ▸ h.bot s.deg f)
      rwa [(C.act b).map_sub, map_smul, smul_sub, sub_add_sub_cancel, C.act_comm b, ← map_smul, ← (C.act a).map_sub] at k)⟩

variable [IsOrderedAddMonoid Λ]

theorem Good.add_mem (h : C.Good N) (m : w ∈ N.dom) (p : 0 ≤ v) : w + v ∈ N.dom := h.upper (le_add_of_nonneg_right p) m

variable (C N) in
def coh [LinearOrder I] (ρ : I → ℕ) (v : I → Λ) (x : I → ℕ → C.R) (w : Λ) : ℤ → ℝ≥0∞ :=
  multiCubeCohomologyDim ρ (fun i c => C.act (x i c)) (fun s => N.A (w + ∑ i ∈ s, v i)) fun s => N.B (w + ∑ i ∈ s, v i)

theorem Reg.coh_le [LinearOrder I] [Fintype I] (r : C.Reg N u a) (h : C.Good N) (m : w ∈ N.dom) (ρ) {v : I → Λ} {x} (d : ∀ i c, C.Deg (v i) (x i c)) (k) :
    C.coh N ρ v x w k ≤ C.coh N ρ v x (w + u) k + C.coh (C.cut N u a) ρ v x (w + u) (k - 1) ∧
      C.coh (C.cut N u a) ρ v x (w + u) k ≤ C.coh N ρ v x (w + u) k + C.coh N ρ v x w (k + 1) := by
  have e (s : Finset I) := add_right_comm w (∑ i ∈ s, v i) u
  have c (s : Finset I) : (C.cut N u a).B (w + u + ∑ i ∈ s, v i) = fullHull (N.B (w + u + ∑ i ∈ s, v i) ⊔ map (C.act a) (N.A (w + ∑ i ∈ s, v i))) := by
    simp only [Cox.cut, ← e, add_sub_cancel_right]
  refine (IsHom.of_injective ρ (f := fun _ => C.act a) ⟨h.top.stable d w, h.bot.stable d w, h.top.stable d (w + u), h.bot.stable d (w + u),
    fun p => e _ ▸ h.top r.deg p, fun _ p => e _ ▸ h.bot r.deg p, by simp [C.act_comm a]⟩
    (fun s => .of_le fun y p => r.inj (h.add_mem m (Finset.sum_nonneg fun i _ => C.nonneg (d i 0))) y p.1 (e s ▸ p.2))
    ((h.toIsMod.cut u a).bot.stable d (w + u)) (fun s => c s ▸ le_hull _) (fun s => almost_iff_le.2 (inf_le_of_right_le (c s).le)) k).imp_right And.right

theorem Reg.good (r : C.Reg N u a) (h : C.Good N) : C.Good (C.cut N u a) := ⟨h.toIsMod.cut u a, fun _ _ l => h.upper (sub_le_sub_right l _),
  fun {n v w q} net m k => by
    have := (r.coh_le h m 1 (x := fun c _ => q c) (fun c _ => C.net net _ (subset_span ⟨c, rfl⟩)) k).2
    simp only [coh, h.exact net m, h.exact net (h.add_mem m (C.nonneg r.deg))] at this
    simpa only [sub_add_cancel, add_zero, nonpos_iff_eq_zero] using this⟩

theorem Regular.good {v : J → Λ} {x e u} (r : C.Regular N v x e) (h : C.Good N) (l : u ⊆ e) : C.Good (C.cuts N v x u) := by
  classical
  induction u using Finset.induction with
  | empty => rwa [h.cuts_empty]
  | insert j u n ih => rw [Finset.insert_subset_iff] at l; rw [cuts_cons n]; exact (r u l.2 j l.1 n).good (ih l.2)

theorem free_net {n} {q : Fin n → C.R} (net : C.IsNet v q) : C.Free (span C.k (.range q)) v := fun S c h => by
  have d (c) := C.net net _ (subset_span ⟨c, rfl⟩)
  refine (exists_inj (C.net net) c (fun p m => (h p m).1.1) fun p m j s a b => ?_).imp fun a k => ⟨k.1, C.net net a k.1, k.2⟩
  obtain ⟨g, w⟩ := h p m
  have z := (le_multiCubeCohomologyDim_zero (g.top.cube d _) (g.bot.cube d _)).trans_eq (g.exact net (g.add_mem w (nsmul_nonneg (C.nonneg (C.net net 0 (zero_mem _))) j)) 0)
  simpa using g.full _ (bot_unique z) (x := s) (by simpa using ⟨a, b⟩)

variable {P Q : Set C.R}

theorem Free.mono (h : C.Free P v) (l : P ⊆ Q) : C.Free Q v := fun S c g => (h S c g).imp fun _ => .imp_left (@l _)

theorem Free.nonneg (h : C.Free P v) : 0 ≤ v := let ⟨_, _, d, _⟩ := h ∅ (by simp) (by simp); C.nonneg d

theorem Free.zero (P : Submonoid C.R) : C.Free P 0 := fun _ _ h => ⟨1, P.one_mem, C.one, fun p m s a => by simp [(h p m).1.unit a]⟩

theorem Free.add {P : Submonoid C.R} (f : C.Free P v) (g : C.Free P u) : C.Free P (v + u) := fun S c h => by
  obtain ⟨a, p, d, i⟩ := f S c h
  obtain ⟨b, q, e, j⟩ := g _ (c.image fun p => (p.1, p.2 + v)) (Set.forall_mem_image.2 fun p m => ⟨(h p m).1, (h p m).1.add_mem (h p m).2 f.nonneg⟩)
  exact ⟨a * b, P.mul_mem p q, C.mul d e, fun p m s x y => i p m s x (j _ ⟨p, m, rfl⟩ _ ((h p m).1.top d x) (by rwa [add_assoc, act_comm, ← act_mul]))⟩

variable [C.Ample] {S : Set (Mod K M Λ)}

theorem Free.exists_reg (f : C.Free P v) (c : S.Countable) (h : ∀ N ∈ S, C.Good N) : ∃ a ∈ P, C.Deg v a ∧ ∀ N ∈ S, C.Reg N v a := by
  obtain ⟨W, big⟩ := Ample.out (C := C)
  obtain ⟨a, p, d, i⟩ := f (S ×ˢ .range W ∩ {p | p.2 ∈ p.1.dom}) ((c.prod (Set.countable_range W)).mono Set.inter_subset_left) fun p m => ⟨h _ m.1.1, m.2⟩
  refine ⟨a, p, d, fun N m => ⟨d, fun {w} l s x y => ?_⟩⟩
  obtain ⟨n, g⟩ := big w
  obtain ⟨b, -, e, j⟩ := g {(N, w)} (by simp) (by simpa using ⟨h N m, l⟩)
  exact j _ rfl s x (i (N, w + (W n - w)) ⟨⟨m, n, by simp⟩, (h N m).add_mem l g.nonneg⟩ _ ((h N m).top e x) (by
    rw [act_comm, add_right_comm]; exact (h N m).bot e y))

theorem Free.reg (f : C.Free P v) (h : C.Good N) : ∃ a, C.Reg N v a := (f.exists_reg (S := {N}) (by simp) (by simpa)).imp fun _ k => k.2.2 N rfl

theorem exists_regular {v : J → Λ} {P : J → Set C.R} (f : ∀ j, C.Free (P j) (v j)) (c : S.Countable) (h : ∀ N ∈ S, C.Good N) (e : Finset J) :
    ∃ x : J → C.R, (∀ j, x j ∈ P j ∧ C.Deg (v j) (x j)) ∧ ∀ N ∈ S, C.Regular N v x e := by
  classical
  induction e using Finset.induction with
  | empty =>
    choose x a b _ using fun j => (f j).exists_reg c h
    exact ⟨x, fun j => ⟨a j, b j⟩, by simp [Regular]⟩
  | insert i e n ih =>
    obtain ⟨x, p, r⟩ := ih
    obtain ⟨a, q, d, k⟩ := (f i).exists_reg (c.image2 e.powerset.countable_toSet (C.cuts · v x ·))
      (Set.forall_mem_image2.2 fun N m u l => (r N m).good (h N m) (Finset.mem_powerset.1 l))
    refine ⟨update x i a, by grind, fun N m u l j o no => ?_⟩
    have k {u} (l : u ⊆ e) := k _ ⟨N, m, u, Finset.mem_powerset.2 l, rfl⟩
    have same {u} (l : u ⊆ e) : C.cuts N v (update x i a) u = C.cuts N v x u := by
      simp +contextual only [cuts, show ∀ j ∈ u, update x i a j = x j by grind]
    obtain rfl | ne := eq_or_ne j i
    · rw [same (by grind), update_self]; exact k (by grind)
    rw [update_of_ne ne]
    by_cases t : i ∈ u
    swap; rw [same (by grind)]; exact r N m u (by grind) j (by grind) no
    have l := Finset.subset_insert_iff.1 l
    have s := r N m _ l j (by grind) (by grind); have g := (r N m).good (h N m) l
    rw [← Finset.insert_erase t, cuts_cons (by simp), same l, update_self]
    exact ⟨s.deg, fun w => s.colon (cuts_cons (C := C) (j := j) (u := u.erase i) (by grind) ▸ k (by grind)) g.1 w
      (g.upper (sub_le_self _ (C.nonneg d)) w)⟩

theorem Free.size_le (f : C.Free P v) (h : C.Good N) (m : w ∈ N.dom) (n : ℕ) : N.size w ≤ N.size (w + n • v) := by
  obtain ⟨a, r⟩ := f.reg h
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ← add_assoc, ← r.size_cut h.1 (h.add_mem m (nsmul_nonneg f.nonneg n))]; exact le_add_of_nonneg_of_le ENNReal.toReal_nonneg ih

theorem Reg.mul_size_le (r : C.Reg N v a) (f : C.Free P v) (h : C.Good N) (m : w - v ∈ N.dom) (n : ℕ) :
    (n + 1) * (C.cut N v a).size w ≤ N.size (w + n • v) := by
  have e (n : ℕ) := r.size_cut h.1 (h.add_mem m (nsmul_nonneg f.nonneg n))
  simp only [add_right_comm _ _ v, sub_add_cancel] at e
  induction n with
  | zero => rw [← e]; simp [Mod.size]
  | succ n ih =>
    rw [← e, show w - v + (n + 1) • v = w + n • v by module]; push_cast; linarith [f.size_le (r.good h) m (n + 1)]

end Cox

end SteinbergForms.Scalar
