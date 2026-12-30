import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.ProductCubes

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Submodule Function Filter MulOpposite
open SteinbergRankThree (Bop)
open scoped ENNReal Finset

variable {K : Lin} [Tensor K] [ValuedField K] {M Λ : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup Λ] [PartialOrder Λ]

section

variable {A B : ComplexSubmodule K M}

theorem mem_hull {s} : s ∈ fullHull B ↔ ∀ᶠ d in denominators K, op d • s ∈ B := .rfl

theorem le_hull (A : ComplexSubmodule K M) : A ≤ fullHull A := almost_iff_le.1 (.of_le le_rfl)

theorem hull_le (f : Full B) (l : A ≤ B) : fullHull A ≤ B := f ((almost_iff_le.2 le_rfl).trans (.of_le l))

@[gcongr] theorem hull_mono (l : A ≤ B) : fullHull A ≤ fullHull B := hull_le (full_fullHull B) (l.trans (le_hull B))

theorem quot_hull (A B : ComplexSubmodule K M) : quot A (fullHull B) = quot A B := by
  rw [← quot_add A (le_hull B), show quot (A ⊓ fullHull B) B = 0 from almost_iff_le.2 inf_le_right, add_zero]

theorem hull_sup (A B : ComplexSubmodule K M) : fullHull (fullHull A ⊔ B) = fullHull (A ⊔ B) :=
  (hull_le (full_fullHull _) (sup_le (hull_mono le_sup_left) (le_sup_right.trans (le_hull _)))).antisymm (by grw [← le_hull A])

theorem mem_of_hull {C : ComplexSubmodule K M} (f : Full C) {g : Endo K M} (h : ∀ s ∈ A, g s ∈ B → s ∈ C) {s} (a : s ∈ A) (b : g s ∈ fullHull B) : s ∈ C :=
  f.mem (Eventually.mono b fun _ m => h _ (smul_mem _ _ a) (by rwa [map_smul]))

theorem countable_of_indep {T : Type} {Z : T → ComplexSubmodule K M} (fin : dim A ≠ ⊤) (f : Full B) (l : ∀ t, Z t ≤ A)
    (h : ∀ (s : Finset T) (z : T → M), (∀ t ∈ s, z t ∈ Z t) → ∑ t ∈ s, z t ∈ B → ∀ t ∈ s, z t ∈ B) : {t | ¬Z t ≤ B}.Countable := by
  classical
  have e (s : Finset T) : ∑ t ∈ s, quot (Z t) B = quot (⨆ t ∈ s, Z t) B := by
    induction s using Finset.induction with
    | empty => simp [quot]
    | insert t s n ih =>
      rw [Finset.sum_insert n, ih, Finset.iSup_insert]; simp only [quot, Submodule.map_sup]
      refine (dim_sup_of_disjoint (disjoint_def.2 ?_)).symm
      rintro _ ⟨x, a, rfl⟩ ⟨_, b, e⟩
      obtain ⟨z, rfl⟩ := (mem_iSup_finset_iff_exists_sum _ _).1 b
      simpa using h (insert t s) (update (z ·) t (-x)) (fun u _ => by by_cases c : u = t <;> simp_all)
        (by simpa [n, Finset.sum_update_of_notMem n, neg_add_eq_sub] using (Submodule.Quotient.eq B).1 e) t (by simp)
  refine (Summable.countable_support_ennreal (f := fun t => quot (Z t) B) (ne_top_of_le_ne_top fin ?_)).mono fun t n z => n (f z)
  exact ENNReal.summable.tsum_le_of_sum_le fun s => (e s).trans_le ((quot_le_dim ..).trans (dim_mono (iSup₂_le fun t _ => l t)))

end

section

variable {I : Type} [LinearOrder I] {ρ : I → ℕ} {x : I → ℕ → Endo K M} {A B A' B' : Finset I → ComplexSubmodule K M}

theorem Stable.hull (b : Stable x B) : Stable x fun s => fullHull (B s) := ⟨b.comm, fun c n m => (mem_hull.1 m).mono fun _ m => by simpa using b.mem c n m⟩

variable [Fintype I]

theorem multiCubeCohomologyDim_hull (a : Stable x A) (b : Stable x B) (k) : multiCubeCohomologyDim ρ x A B k = multiCubeCohomologyDim ρ x A (fun s => fullHull (B s)) k := by
  have := multiCubeCohomologyDim_exact ρ a b b.hull (fun _ => le_hull _) k
  simp only [multiCubeCohomologyDim_eq_zero (A := A ⊓ fun s => fullHull (B s)) (B := B) fun s _ => almost_iff_le.2 inf_le_right, add_zero] at this
  exact this.1.antisymm this.2.2

theorem multiCubeCohomologyDim_of_almost {M' : Type} [AddCommGroup M'] [Module (Bop K)ᵐᵒᵖ M'] {f : Finset I → M →ₗ[(Bop K)ᵐᵒᵖ] M'} {x'} {A' B' : Finset I → ComplexSubmodule K M'} (a : Stable x A) (b : Stable x B)
    (a' : Stable x' A') (b' : Stable x' B')
    (h : ∀ s, (∀ v ∈ A s, f s v ∈ A' s ∧ (f s v ∈ B' s ↔ v ∈ B s)) ∧ A' s ≤ fullHull (B' s ⊔ Submodule.map (f s) (A s)))
    (e : ∀ s c, ∀ i ∉ s, ∀ v ∈ A s, x' i c (f s v) - f (insert i s) (x i c v) ∈ B' (insert i s)) (k) : multiCubeCohomologyDim ρ x' A' B' k = multiCubeCohomologyDim ρ x A B k := by
  have := IsHom.exact ρ ⟨a, b, a', b', fun m => ((h _).1 _ m).1, fun m => ((h _).1 _ m).2.2, e⟩ k
  simp only [multiCubeCohomologyDim_eq_zero fun s _ => almost_iff_le.2 (h s).2, multiCubeCohomologyDim_eq_zero (A := fun s => A s ⊓ Submodule.comap (f s) (B' s)) (B := B) fun s _ => .of_le
    fun v m => ((h s).1 v m.1).2.1 m.2, zero_add, add_zero] at this
  exact this.2.1.antisymm this.1

end

variable (K M Λ) in
structure Cox where
  (k R : Type)
  [field : Field k]
  [uncountable : Uncountable k]
  [ring : CommRing R]
  [algebra : Algebra k R]
  act : R →ₙ+* Endo K M
  Deg : Λ → R → Prop
  IsNet {n : ℕ} : Λ → (Fin n → R) → Prop
  nonneg {v a} : Deg v a → 0 ≤ v
  one : Deg 0 1
  mul {v w a b} : Deg v a → Deg w b → Deg (v + w) (a * b)
  net {n v} {q : Fin n → R} : IsNet v q → ∀ a ∈ span k (.range q), Deg v a
  const (t : k) : Deg 0 (algebraMap k R t)

attribute [instance] Cox.field Cox.uncountable Cox.ring Cox.algebra

variable (K M Λ) in
@[ext] structure Mod where
  (A B : Λ → ComplexSubmodule K M)
  dom : Set Λ

namespace Cox

variable (C : Cox K M Λ)

theorem act_mul (a b s) : C.act (a * b) s = C.act a (C.act b s) := by rw [map_mul]; rfl

theorem act_comm (a b s) : C.act a (C.act b s) = C.act b (C.act a s) := by rw [← act_mul, mul_comm, act_mul]

def Acts (A : Λ → ComplexSubmodule K M) : Prop := ∀ ⦃v a w s⦄, C.Deg v a → s ∈ A w → C.act a s ∈ A (w + v)

structure IsMod (N : Mod K M Λ) : Prop where
  top : C.Acts N.A
  bot : C.Acts N.B
  full (w) : Full (N.B w)
  finite (w) : dim (N.A w) ≠ ⊤
  unit {w s} : s ∈ N.A w → C.act 1 s = s

def Inj (N : Mod K M Λ) (v : Λ) (a : C.R) (w : Λ) : Prop := ∀ s ∈ N.A w, C.act a s ∈ N.B (w + v) → s ∈ N.B w

variable {C} {N : Mod K M Λ} {v w : Λ} {n : ℕ} {q : Fin n → C.R} {a b : C.R}

theorem Acts.hull {A} (h : C.Acts A) : C.Acts fun w => fullHull (A w) := fun _ _ _ _ d m => (mem_hull.1 m).mono fun _ m => by simpa using h d m

theorem IsMod.smul_mem (h : C.IsMod N) {t : C.k} (z : t ≠ 0) {s} : C.act (t • a) s ∈ N.B w ↔ C.act a s ∈ N.B w := by
  have k (t : C.k) {a} (m : C.act a s ∈ N.B w) : C.act (t • a) s ∈ N.B w := by simpa [Algebra.smul_def] using h.bot (C.const t) m
  exact ⟨fun m => inv_smul_smul₀ z a ▸ k t⁻¹ m, k t⟩

theorem IsMod.pencil (h : C.IsMod N) (da : C.Deg v a) (db : C.Deg v b) (inj : ∀ j : ℕ, C.Inj N v a (w + j • v)) :
    {t : C.k | ¬C.Inj N v (a + t • b) w}.Countable := by
  classical
  refine Set.Countable.mono (fun t n => by exact fun l => n fun s x y => l ⟨x, y⟩)
    (countable_of_indep (Z := fun t : C.k => N.A w ⊓ comap (C.act (a + t • b)) (N.B (w + v))) (h.finite w) (h.full w) (fun _ => inf_le_left) fun s => ?_)
  have up {A} (k : C.Acts A) (t : C.k) {w s} (m : s ∈ A w) : C.act (a + t • b) s ∈ A (w + v) := by
    simpa [Algebra.smul_def] using add_mem (k da m) (by simpa using k (C.const t) (k db m))
  induction s using Finset.induction generalizing w with
  | empty => simp
  | insert u s n ih =>
    intro z m e
    rw [Finset.sum_insert n] at e; rw [Finset.forall_mem_insert] at m ⊢
    have k := ih (w := w + v) (fun j => by simpa [succ_nsmul', add_assoc] using inj (j + 1)) (fun t => C.act (a + u • b) (z t))
      (fun t i => ⟨up h.top u (m.2 t i).1, mem_comap.2 (C.act_comm .. ▸ up h.bot u (m.2 t i).2)⟩)
      (by rw [← map_sum, ← Submodule.add_mem_iff_right _ (mem_comap.1 m.1.2), ← map_add]; exact up h.bot u e)
    have k (t) (i : t ∈ s) : z t ∈ N.B w := by
      refine (by simpa using inj 0 : C.Inj N v a w) _ (m.2 t i).1 ((h.smul_mem (sub_ne_zero.2 (ne_of_mem_of_not_mem i n))).1 ?_)
      rw [show (t - u) • a = t • (a + u • b) - u • (a + t • b) by module, map_sub, Algebra.smul_def t, Algebra.smul_def u (a + _), map_mul, map_mul]
      simpa only [add_zero] using! sub_mem (h.bot (C.const t) (k t i)) (h.bot (C.const u) (m.2 t i).2)
    exact ⟨(Submodule.add_mem_iff_left _ (sum_mem k)).1 e, k⟩

def saturate (N : Mod K M Λ) (v : Λ) (a : C.R) : Mod K M Λ :=
  { N with B w := fullHull (⨆ j : ℕ, comap (C.act (a ^ j)) (N.B (w + j • v))) }

theorem IsMod.mem_torsion (h : C.IsMod N) (d : C.Deg v a) {s} :
    s ∈ ⨆ j : ℕ, comap (C.act (a ^ j)) (N.B (w + j • v)) ↔ ∃ j : ℕ, C.act (a ^ j) s ∈ N.B (w + j • v) :=
  mem_iSup_of_directed _ (monotone_nat_of_le_succ fun j s m => by simpa [pow_succ', succ_nsmul, add_assoc] using h.bot d m).directed_le

theorem IsMod.saturate (h : C.IsMod N) (d : C.Deg v a) : C.IsMod (saturate N v a) ∧ ∀ w, C.Inj (saturate N v a) v a w := by
  refine ⟨⟨h.top, .hull fun u b w s e m => ?_, fun _ => full_fullHull _, h.finite, h.unit⟩, fun w _ => mem_of_hull (full_fullHull _) fun s _ m => ?_⟩
  all_goals obtain ⟨j, m⟩ := (h.mem_torsion d).1 m
  · exact (h.mem_torsion d).2 ⟨j, by rw [act_comm, add_right_comm]; exact h.bot e m⟩
  · exact le_hull _ ((h.mem_torsion d).2 ⟨j + 1, by rwa [pow_succ, act_mul, succ_nsmul', ← add_assoc]⟩)

theorem IsMod.mem_of_torsion (h : C.IsMod N) (d : ∀ c, C.Deg v (q c))
    (inj : ∀ j : ℕ, ∀ s ∈ N.A (w + j • v), (∀ c, C.act (q c) s ∈ N.B (w + j • v + v)) → s ∈ N.B (w + j • v)) {s} (m : s ∈ N.A w)
    (t : ∀ c, s ∈ (Cox.saturate N v (q c)).B w) : s ∈ N.B w := by
  refine (h.full w).mem ((eventually_all.2 t).mono fun x t => ?_)
  choose e t using fun c => (h.mem_torsion (d c)).1 (t c)
  suffices ∀ (j : ℕ), ∀ s ∈ N.A (w + j • v), (∀ c, C.act (q c ^ e c) s ∈ N.B (w + j • v + e c • v)) → s ∈ N.B (w + j • v) by
    simpa using this 0 (op x • s) (by simpa using Submodule.smul_mem _ _ m) (by simpa using t)
  clear * - h d inj
  induction e using WellFoundedLT.induction with | _ e ih
  intro j s m t
  by_cases! z : ∃ c, e c = 0
  · obtain ⟨c, z⟩ := z; simpa [z, h.unit m] using t c
  refine inj j s m fun c => ?_
  obtain ⟨l, z⟩ := Nat.exists_eq_add_one_of_ne_zero (z c)
  have ih := ih (update e c l) (by simp [z]) (j + 1)
  rw [succ_nsmul, ← add_assoc] at ih
  refine ih _ (h.top (d c) m) fun b => ?_
  obtain rfl | ne := eq_or_ne b c
  · simpa [z, pow_succ, succ_nsmul', add_assoc] using t b
  · rw [update_of_ne ne, act_comm, add_right_comm]; exact h.bot (d c) (t b)

theorem exists_inj (d : ∀ a ∈ span C.k (.range q), C.Deg v a) {S : Set (Mod K M Λ × Λ)} (c : S.Countable) (h : ∀ p ∈ S, C.IsMod p.1)
    (inj : ∀ p ∈ S, ∀ j : ℕ, ∀ s ∈ p.1.A (p.2 + j • v), (∀ c, C.act (q c) s ∈ p.1.B (p.2 + j • v + v)) → s ∈ p.1.B (p.2 + j • v)) :
    ∃ a ∈ span C.k (.range q), ∀ p ∈ S, C.Inj p.1 v a p.2 := by
  have mq (c) : q c ∈ span C.k (.range q) := subset_span ⟨c, rfl⟩
  have sat (p m c) := (h p m).saturate (d _ (mq c))
  suffices ∀ s : Finset (Fin n), ∃ a ∈ span C.k (.range q), ∀ c ∈ s, ∀ p ∈ S, ∀ j : ℕ, C.Inj (saturate p.1 v (q c)) v a (p.2 + j • v) from
    (this .univ).imp fun a => .imp_right fun k p m s x y => (h p m).mem_of_torsion (fun c => d _ (mq c)) (inj p m) x fun c =>
      (by simpa using k c (by simp) p m 0 : C.Inj (saturate p.1 v (q c)) v a p.2) s x
        (le_hull _ (mem_iSup_of_mem 0 (by simpa using (h p m).bot C.one y)))
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨a, m, k⟩ := ih
    suffices ∀ᶠ t : C.k in cocountable, ∀ c ∈ insert i s, ∀ p ∈ S, ∀ j : ℕ, C.Inj (saturate p.1 v (q c)) v (a + t • q i) (p.2 + j • v) by
      by_contra no
      exact Set.not_countable_univ ((mem_cocountable.1 this).mono fun t _ y => no ⟨_, add_mem m (Submodule.smul_mem _ t (mq i)), y⟩)
    have : CountableInterFilter (cocountable : Filter C.k) := CardinalInterFilter.toCountableInterFilter _ Cardinal.aleph0_lt_aleph_one
    simp only [eventually_all_finset, eventually_countable_ball c, eventually_countable_forall (ι := ℕ)]
    refine (Finset.forall_mem_insert ..).2 ⟨fun p l j => mem_cocountable.2 ?_, fun e o p l j => mem_cocountable.2 <|
      (sat p l e).1.pencil (d a m) (d _ (mq i)) fun u => by simpa [add_nsmul, add_assoc] using k e o p l (j + u)⟩
    apply ((((sat p l i).1.pencil (w := p.2 + j • v) (d _ (mq i)) (d a m) fun _ => (sat p l i).2 _).preimage inv_injective).insert 0).mono
    refine fun t n => or_iff_not_imp_left.2 fun z y => n fun s x b => y s x (((sat p l i).1.smul_mem z).1 ?_)
    rwa [smul_add, smul_inv_smul₀ z, add_comm _ a]

end Cox

end SteinbergForms.Scalar
