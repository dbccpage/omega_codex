import Gln.GaussianModel.Foundations.Sites.Independence
import Gln.GaussianModel.MaassForms.RichFields.Mixture
import Gln.GaussianModel.MaassForms.RichFields.Point

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv
noncomputable section

variable {Ω Ω' : Lin} {ι : Type} [Finite ι] {α : Type*} {S : Set Site}

section Sited
variable [Sited Ω] [Sited Ω'] {k F : SubField Ω} {N A N' A' : Ω.Sub Unit}

def rawHull (k : SubField Ω) (Λ : ℝ) (N A : Ω.Sub ι) : ℝ := ⨅ K : {K : Ω.Sub ι // k K}, exc N K.1 + Λ * exc K.1 A

@[simp] theorem unnormalisedHull_perm (g) (Λ : ℝ) (N A : Ω.Sub ι) : rawHull k Λ (perm g N) (perm g A) = rawHull k Λ N A :=
  (Function.Surjective.iInf_congr (fun K : {K : Ω.Sub ι // k K} => (⟨perm g K.1, k.perm_mem g K.2⟩ : {K : Ω.Sub ι // k K}))
    (fun K => ⟨⟨perm g⁻¹ K.1, k.perm_mem _ K.2⟩, by simp⟩) (by simp)).symm

variable (Ω) in
def Sys.setoid : Setoid (Ω.Sub Unit × Ω.Sub Unit) where
  r p q := ∃ g, perm g p.1 = q.1 ∧ perm g p.2 = q.2
  iseqv := ⟨fun _ => ⟨1, perm_one _, perm_one _⟩, fun ⟨g, a, b⟩ => ⟨g⁻¹, by simp [← a], by simp [← b]⟩,
    fun ⟨g, a, b⟩ ⟨h, c, d⟩ => ⟨h * g, by rw [perm_mul, a, c], by rw [perm_mul, b, d]⟩⟩

variable (Ω) in
def Sys : Type := Quotient (Sys.setoid Ω)

def sys (N A : Ω.Sub Unit) : Sys Ω := Quotient.mk _ (N, A)

theorem sys_eq_iff : sys N A = sys N' A' ↔ ∃ g, perm g N = N' ∧ perm g A = A' := Quotient.eq (r := Sys.setoid Ω)

@[simp] theorem sys_perm (g) (N A : Ω.Sub Unit) : sys (perm g N) (perm g A) = sys N A := (sys_eq_iff.2 ⟨g, rfl, rfl⟩).symm

namespace Sys

@[irreducible] def source (X : Sys Ω) : Ω.Sub Unit := (Quotient.out X).1

@[irreducible] def kernel (X : Sys Ω) : Ω.Sub Unit := (Quotient.out X).2

@[simp] theorem sys_source (X : Sys Ω) : sys X.source X.kernel = X := by unfold source kernel; exact Quotient.out_eq X

theorem exists_perm (N A : Ω.Sub Unit) : ∃ g, (sys N A).source = perm g N ∧ (sys N A).kernel = perm g A :=
  (sys_eq_iff.1 (sys_source (sys N A)).symm).imp fun _ h => ⟨h.1.symm, h.2.symm⟩

theorem exists_rep (X : Sys Ω) : ∃ N A, sys N A = X := ⟨_, _, X.sys_source⟩

theorem exists_sites (N A : Ω.Sub Unit) : ∃ S : Set Site, S.Countable ∧ On S N ∧ On S A :=
  Site.exists_large ((eventually_on N).and (eventually_on A))

theorem exists_off (X : Sys Ω) (c : S.Countable) : ∃ (N A : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T N ∧ On T A ∧ sys N A = X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨T, t, n, a⟩ := exists_sites N A
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, _, _, t.image g, d, On.image n g, On.image a g, sys_perm ..⟩

theorem exists_mul (X Y : Sys Ω) : ∃ Z : Sys Ω, ∀ S N A N' A', On S N → On S A → On Sᶜ N' → On Sᶜ A' → sys N A = X → sys N' A' = Y →
    Z = sys (N ⊓ N') (A ⊔ A') := by
  obtain ⟨M, B, rfl⟩ := X.exists_rep
  obtain ⟨T, t, m, b⟩ := exists_sites M B
  obtain ⟨M', B', T', t', d, m', b', rfl⟩ := Y.exists_off t
  refine ⟨sys (M ⊓ M') (B ⊔ B'), fun S N A N' A' n a n' a' e e' => ?_⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  obtain ⟨h, rfl, rfl⟩ := sys_eq_iff.1 e'.symm
  rw [on_perm] at n a n' a'
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (S := T ∩ g ⁻¹' S) (T := T' ∩ h ⁻¹' Sᶜ) (t.mono Set.inter_subset_left) (t'.mono Set.inter_subset_left) g h
    (d.mono Set.inter_subset_left Set.inter_subset_left)
    ((disjoint_compl_right (a := S)).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  refine sys_eq_iff.2 ⟨u, ?_, ?_⟩
  · rw [Hom.map_inf, On.congr (On.inter m n) p, On.congr (On.inter m' n') q]
  · rw [Hom.map_sup, On.congr (On.inter b a) p, On.congr (On.inter b' a') q]

@[irreducible] def mul (X Y : Sys Ω) : Sys Ω := (exists_mul X Y).choose

instance instMul : Mul (Sys Ω) := ⟨mul⟩
instance instOne : One (Sys Ω) := ⟨sys ⊤ ⊥⟩
instance instInhabited : Inhabited (Sys Ω) := ⟨1⟩

theorem one_def : (1 : Sys Ω) = sys ⊤ ⊥ := rfl

theorem _root_.Maass.sys_mul (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A') : sys N A * sys N' A' = sys (N ⊓ N') (A ⊔ A') := by
  change mul _ _ = _
  unfold mul
  exact (exists_mul (sys N A) (sys N' A')).choose_spec S _ _ _ _ n a n' a' rfl rfl

theorem _root_.Maass.sys_mul_of_disjoint {T : Set Site} (d : Disjoint S T) (n : On S N) (a : On S A) (n' : On T N') (a' : On T A') :
    sys N A * sys N' A' = sys (N ⊓ N') (A ⊔ A') := sys_mul n a (On.compl n' d) (On.compl a' d)

theorem exists_pair (X Y : Sys Ω) : ∃ (N A N' A' : _) (S : Set Site), S.Countable ∧ On S N ∧ On S A ∧ On Sᶜ N' ∧ On Sᶜ A' ∧ sys N A = X ∧ sys N' A' = Y := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨S, s, n, a⟩ := exists_sites N A
  obtain ⟨N', A', T, -, d, n', a', rfl⟩ := Y.exists_off s
  exact ⟨_, _, _, _, S, s, n, a, On.compl n' d, On.compl a' d, rfl, rfl⟩

protected theorem mul_comm (X Y : Sys Ω) : X * Y = Y * X := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  rw [sys_mul n a n' a', sys_mul n' a' (by rwa [compl_compl]) (by rwa [compl_compl]), inf_comm, sup_comm]

protected theorem mul_one (X : Sys Ω) : X * 1 = X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  rw [one_def, sys_mul (on_univ N) (on_univ A) (Class.top _) (Class.bot _), inf_top_eq, sup_bot_eq]

instance : CommMonoid (Sys Ω) where
  mul_comm := Sys.mul_comm
  mul_one := Sys.mul_one
  one_mul X := (Sys.mul_comm ..).trans X.mul_one
  mul_assoc X Y Z := by
    obtain ⟨N, A, rfl⟩ := X.exists_rep
    obtain ⟨S, s, n, a⟩ := exists_sites N A
    obtain ⟨N', A', T, t, d, n', a', rfl⟩ := Y.exists_off s
    obtain ⟨M, B, U, -, e, m, b, rfl⟩ := Z.exists_off (s.union t)
    have ⟨e₁, e₂⟩ := Set.disjoint_union_left.1 e
    rw [sys_mul_of_disjoint d n a n' a', sys_mul_of_disjoint e₂ n' a' m b,
      sys_mul_of_disjoint e (Class.inf _ (On.inl n) (On.inr n')) (Class.sup _ (On.inl a) (On.inr a')) m b,
      sys_mul_of_disjoint (Set.disjoint_union_right.2 ⟨d, e₁⟩) n a (Class.inf _ (On.inl n') (On.inr m)) (Class.sup _ (On.inl a') (On.inr b)),
      inf_assoc, sup_assoc]

def rank (X : Sys Ω) : ℝ := exc X.source X.kernel

def size (X : Sys Ω) : ℝ := rk X.source

def hull (X : Sys Ω) (k : SubField Ω) (Λ : ℝ) : ℝ := rawHull k Λ X.source X.kernel / X.rank

structure Over (X : Sys Ω) (k F : SubField Ω) : Prop where
  source : k X.source
  kernel : F X.kernel
  pos : 0 < X.rank

@[simp] theorem rank_sys (N A : Ω.Sub Unit) : (sys N A).rank = exc N A := by
  obtain ⟨g, n, a⟩ := exists_perm N A; simp [rank, n, a]

@[simp] theorem size_sys (N A : Ω.Sub Unit) : (sys N A).size = rk N := by
  obtain ⟨g, n, a⟩ := exists_perm N A; simp [size, n]

theorem hull_sys (N A : Ω.Sub Unit) (k : SubField Ω) (Λ : ℝ) : (sys N A).hull k Λ = rawHull k Λ N A / exc N A := by
  obtain ⟨g, n, a⟩ := exists_perm N A; simp [hull, n, a]

@[simp] theorem over_sys : (sys N A).Over k F ↔ k N ∧ F A ∧ 0 < exc N A := by
  obtain ⟨g, n, a⟩ := exists_perm N A
  exact ⟨fun ⟨p, q, r⟩ => by simp_all, fun h => by constructor <;> simp_all⟩

theorem rank_nonneg (X : Sys Ω) : 0 ≤ X.rank := exc_nonneg ..
theorem rank_le_size (X : Sys Ω) : X.rank ≤ X.size := excess_le_rk₂ ..
theorem size_le_one (X : Sys Ω) : X.size ≤ 1 := rk_le_one _
@[simp] theorem rank_one : (1 : Sys Ω).rank = 1 := by simp [one_def]
@[simp] theorem size_one : (1 : Sys Ω).size = 1 := by simp [one_def]
@[simp] theorem Over.one : (1 : Sys Ω).Over k F := over_sys.2 ⟨Class.top _, Class.bot _, by simp⟩

theorem Over.mono {X : Sys Ω} {k' F' : SubField Ω} (h : X.Over k F) (l : k ≤ k') (l' : F ≤ F') : X.Over k' F' := ⟨l h.1, l' h.2, h.3⟩
theorem Over.top {X : Sys Ω} (h : X.Over k F) : X.Over k ⊤ := h.mono le_rfl le_top

def map (x : PPoint F Ω') (X : Sys Ω) : Sys Ω' := sys (x X.source) (x X.kernel)

theorem map_sys (x : PPoint F Ω') (n : F N) (a : F A) : (sys N A).map x = sys (x N) (x A) := by
  obtain ⟨g, p, q⟩ := exists_perm N A
  rw [map, p, q, x.map_perm g n, x.map_perm g a, sys_perm]

def IsSub (k : SubField Ω) (K X : Sys Ω) : Prop := ∃ C N A, k C ∧ C ≤ N ∧ sys C A = K ∧ sys N A = X

def IsMix [Fintype α] (k : SubField Ω) (X : Sys Ω) (p : α → ℝ) (Y : α → Sys Ω) : Prop :=
  ∃ (Q : Partition Ω α) (N A : α → Ω.Sub Unit), Q.In k.toClass ∧ sys (Q.mix N) (Q.mix A) = X ∧
    ∀ a, Q.Off (N a) ∧ Q.Off (A a) ∧ sys (N a) (A a) = Y a ∧ rk (Q a) * (Y a).rank = p a * X.rank

def Incl (k : SubField Ω) (ε : ℝ) (X Y : Sys Ω) : Prop := ∃ Q N A N' A', k Q ∧ Q ≠ ⊥ ∧ sys N A = X * sys Q ⊥ ∧ sys N' A' = Y ∧ N ≤ N' ∧
  dist (N ⊓ A) (N ⊓ A') ≤ ε * Y.rank ∧ exc N' (N ⊔ A') ≤ ε * Y.rank

def Covers (k : SubField Ω) (ε : ℝ) (X Y : Sys Ω) : Prop :=
  ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ, 0 ≤ Λ → (Y * M).hull k Λ ≤ (X * M).hull k Λ + ε * Λ

end Sys
end Sited

namespace Sys
variable [Tensor Ω] {k F : SubField Ω} {X Y : Sys Ω} {N A N' A' : Ω.Sub Unit}

theorem _root_.Maass.excess_inf_sup_of_on_compl₂ (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A') : exc (N ⊓ N') (A ⊔ A') = exc N A * exc N' A' := by
  have p (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext x; simp
  have u : On Sᶜ (N' ⊔ A') := Class.sup _ n' a'
  have v : On S (N ⊔ A) := Class.sup _ n a
  have e : N ⊓ N' ⊔ (A ⊔ A') = A ⊔ (A' ⊔ (N ⊔ A) ⊓ (N' ⊔ A')) := by
    rw [(On.indep_compl n u).sup_inf (On.indep_compl a u), (On.indep_compl n n').inf_sup (On.indep_compl n a')]
    apply le_antisymm <;> simp only [sup_le_iff] <;> (repeat' constructor) <;> order
  have f : A ⊓ (A' ⊔ (N ⊔ A) ⊓ (N' ⊔ A')) = A ⊓ (N' ⊔ A') := by
    refine le_antisymm (inf_le_inf_left _ (sup_le le_sup_right inf_le_right)) (le_inf inf_le_left (le_sup_of_le_right (inf_le_inf_right _ le_sup_right)))
  have r := rk_layer_pow (On.indep_compl v u) (On.indep_compl v a') le_sup_right
  have m := rk_sup_add_inf A (A' ⊔ (N ⊔ A) ⊓ (N' ⊔ A'))
  rw [p, p] at r
  rw [f, r, (On.indep_compl a u).rk_inf] at m
  simp only [exc, e, (On.indep_compl a a').rk_sup]
  simp only [Nat.card_unique, Nat.cast_one] at m
  linarith

@[simp] theorem rank_mul (X Y : Sys Ω) : (X * Y).rank = X.rank * Y.rank := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  simp only [sys_mul n a n' a', rank_sys, excess_inf_sup_of_on_compl₂ n a n' a']

@[simp] theorem size_mul (X Y : Sys Ω) : (X * Y).size = X.size * Y.size := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  simp only [sys_mul n a n' a', size_sys, (On.indep_compl n n').rk_inf]

@[simp] theorem rank_pow (X : Sys Ω) (m : ℕ) : (X ^ m).rank = X.rank ^ m := by induction m <;> simp [pow_succ, *]
@[simp] theorem size_pow (X : Sys Ω) (m : ℕ) : (X ^ m).size = X.size ^ m := by induction m <;> simp [pow_succ, *]

theorem Over.mul (x : X.Over k F) (y : Y.Over k F) : (X * Y).Over k F := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  rw [over_sys] at x y
  rw [sys_mul n a n' a', over_sys, excess_inf_sup_of_on_compl₂ n a n' a']
  exact ⟨k.inf x.1 y.1, Class.sup _ x.2.1 y.2.1, mul_pos x.2.2 y.2.2⟩

theorem Over.pow (x : X.Over k F) (m : ℕ) : (X ^ m).Over k F := by
  induction m with
  | zero => simp
  | succ m h => rw [pow_succ]; exact h.mul x

theorem Over.prod {s : Finset α} {X : α → Sys Ω} (h : ∀ a ∈ s, (X a).Over k F) : (∏ a ∈ s, X a).Over k F :=
  Finset.prod_induction _ (Over · k F) (fun _ _ => .mul) .one h

end Sys
end
end Maass
