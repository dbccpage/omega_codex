import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestsOfLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.LimitRing

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix
open GaussianFoundations.TestsBoundedBy (spare)
open FormsAsCovers.Labels (ultralimitOperator tendsto_norm_ultralimitOperator)

local notation "I" => ℕ × ℕ × ℕ

variable {B : Ground} {P α β γ : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b e : Deg H} {s t : I → Y.Ring}

local notation "𝐡" => Tests.Space.polar H

structure Joins (a b : Deg H) (s : I → Y.Ring) : Prop where
  left : Grand.Limit.IsConvex a.1
  right : Grand.Limit.IsConvex b.1
  mem (q) : s q ∈ Y.all.sec ↑(b - a)

theorem Joins.mul (k : Joins b e t) (h : Joins a b s) : Joins a e (t * s) := ⟨h.1, k.2, fun q => Y.all.mul_mem_sub (h.3 q) (k.3 q)⟩

theorem Joins.one (h : Grand.Limit.IsConvex a.1) : Joins a a (1 : I → Y.Ring) := ⟨h, h, fun _ => Y.all.one_mem_sub a⟩

theorem Joins.smul (h : Joins a b s) (g : 𝔖) : Joins a b (g • s) := ⟨h.1, h.2, fun q => Y.hasSwaps.copy g (h.3 q)⟩

variable (A Y H) in
structure Inner where
  n : Deg H → ℕ
  act (a b : Deg H) : (I → Y.Ring) → Matrix (Fin (n b)) (Fin (n a)) (Op A.L)
  add {a b : Deg H} {s t : I → Y.Ring} : Joins a b s → Joins a b t → act a b (s + t) = act a b s + act a b t
  mul {a b c : Deg H} {s t : I → Y.Ring} : Joins a b s → Joins b c t → act b c t * act a b s = act a c (t * s)
  null {a b : Deg H} {s : I → Y.Ring} : Joins a b s → Y.seq s = 0 → act a b s = 0
  isLocal {a b : Deg H} {s : I → Y.Ring} : Joins a b s → ∀ i j, B.IsLocal (A.ι (act a b s i j))
  site : Site ↪ Site
  range_site : Set.range site = B.rowsᶜ
  smul {a b : Deg H} {s : I → Y.Ring} {g g' : 𝔖} : Joins a b s → (∀ t ∈ B.rows, g' t = t) → (∀ t, g' (site t) = site (g t)) → act a b (g • s) = g' • act a b s
  {C : Type}
  [field : OpField C]
  j : Y.flat.C →ₒ C
  κ : C →ₒ Op A.L
  κ_mem (c) : ∃ u : I → B.E, A.ι (κ c) = UltraPower.mk tripleUltrafilter u ∧ ∀ q, u q ∈ B.consts
  const {a : Deg H} (c : I → _) : Grand.Limit.IsConvex a.1 → act a a (Y.const <| c ·) = κ (j (QuaternionForms.move site (mk₃ (UltraPower.mk late <| c ·)))) • act a a 1
  own : Set Site
  room : own ⊆ B.rows ∧ (B.rows \ own).Infinite
  one {a : Deg H} (i j : Fin (n a)) : Grand.Limit.IsConvex a.1 → ∃ c, Lies own c ∧ κ c = act a a 1 i j
  group : Subgroup B.G
  fixed {a b : Deg H} {s : I → Y.Ring} : Joins a b s → ∀ i j, ∃ u, A.ι (act a b s i j) = UltraPower.mk tripleUltrafilter u ∧ ∀ q, ∀ g ∈ group, B.act g (u q) = u q

attribute [instance] Inner.field

namespace Ground
variable {J : Type} [Countable J] {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} (h : B.SplitsAt 𝒮) (c : B.Cell 𝒮) (m : ℕ) {M M' : Matrix α β (Op A.L)} {N : Matrix β γ (Op A.L)}

def Cell.mat (M : Matrix α β (Op A.L)) : Matrix α β (Op (c.Λ m).L) := M.map fun x => c.loc m (A.ι x)

include h in
theorem SplitsAt.mat_add (p : ∀ i j, B.IsLocal (A.ι (M i j))) (q : ∀ i j, B.IsLocal (A.ι (M' i j))) : c.mat m (M + M') = c.mat m M + c.mat m M' :=
  Matrix.ext fun i j => (congrArg (c.loc m) (map_add A.ι ..)).trans (map_add (h.loc c m) ⟨_, p i j⟩ ⟨_, q i j⟩)

include h in
theorem SplitsAt.mat_mul [Fintype β] (p : ∀ i j, B.IsLocal (A.ι (M i j))) (q : ∀ i j, B.IsLocal (A.ι (N i j))) : c.mat m (M * N) = c.mat m M * c.mat m N :=
  Matrix.ext fun i k => .trans (b := h.loc c m (∑ j, ⟨_, p i j⟩ * ⟨_, q j k⟩)) (congrArg (c.loc m) (by simp [mul_apply])) (by simp only [map_sum, _root_.map_mul]; rfl)

theorem SplitsAt.exists_single [Fintype α] [Fintype β] (M : Matrix α β h.ring) :
    ∃ (k : ℝ) (z : h.ring), ∀ {R : Type} [OpField R] (ψ : h.ring →+* R), Mx.rk (M.map ψ) = k * ‖ψ z‖ := by
  classical
  obtain e | ⟨⟨p⟩⟩ := isEmpty_or_nonempty (α × β)
  · exact ⟨0, 0, fun ψ => by rw [zero_mul, Mx.rk_eq_zero]; exact Matrix.ext fun i j => e.elim (i, j)⟩
  have := Nonempty.intro p
  let N : Matrix (α × β) (α × β) h.ring := M.submatrix Prod.fst Prod.snd
  obtain ⟨K, _, j, mem⟩ := B.matrix
  obtain ⟨S, -, k, l⟩ := (Nominal.lies fun i j => (N i j).1).exists_countable
  obtain ⟨E, T, u, -, d, o⟩ := FormsAsCovers.Hall.exists_units (α × β) K k
  let f : K →+* h.ring := ((UltraPower.diag 𝒮).comp j).toRingHom.codRestrict _ fun x => h.isLocal ⟨fun _ => j x, B.mem_seqs.2 fun _ => B.le (mem x)⟩
  refine ⟨Fintype.card (α × β), ∑ i, ∑ j, f (E i j) * N i j, fun ψ => ?_⟩
  simp only [map_sum, _root_.map_mul]
  exact ((Mx.rk_submatrix_le (N.map ψ) (·, p.2) (p.1, ·)).antisymm (Mx.rk_submatrix_le (M.map ψ) ..)).trans (rk_fold ((u.map f).map ψ) (N.map ψ) fun a b i k =>
    Commute.map (x := f (E a b)) (y := N i k) (Subtype.ext (((l.apply i).apply k).apart (UltraPower.lies_mk 𝒮 fun _ => j.lies_iff.2 (o a b)) d).commute.symm) ψ)

include h in
theorem SplitsAt.tendsto_mat [Fintype α] [Fintype β] (p : ∀ i j, B.IsLocal (A.ι (M i j))) : Tendsto (fun m => Mx.rk (c.mat m M)) late (𝓝 (Mx.rk M)) := by
  obtain ⟨k, z, e⟩ := h.exists_single (.of fun i j => ⟨_, p i j⟩)
  rw [← Mx.rk_map (φ := c.act A) (norm_hom (c.act A)) M, (Matrix.ext fun i j => (p i j).act_eq c : M.map (c.act A) = M.map (c.lim A))]
  convert (tendsto_norm_ultralimitOperator fun m => h.loc c m z).const_mul k with m
  exacts [e (h.loc c m), e (ultralimitOperator.comp (RingHom.pi (h.loc c)))]

end Ground

namespace Inner
variable (R : Inner Y H A) (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m : ℕ)

def Acts (f : Y.flat.Fn) (x : Op A.L) : Prop := ∀ ⦃a b : Deg H⦄ ⦃s t⦄, Joins a b s → Joins a b t → f * Y.seq s = Y.seq t → QuaternionForms.move R.site x • R.act a b s = R.act a b t

abbrev on (a b : Deg H) (s : I → Y.Ring) := c.mat m (R.act a b s)

include h in
theorem on_add (p : Joins a b s) (q : Joins a b t) : R.on c m a b (s + t) = R.on c m a b s + R.on c m a b t := by rw [on, R.add p q, h.mat_add c m (R.isLocal p) (R.isLocal q)]

include h in
theorem on_mul (p : Joins a b s) (q : Joins b e t) : R.on c m b e t * R.on c m a b s = R.on c m a e (t * s) := by rw [← h.mat_mul c m (R.isLocal q) (R.isLocal p), R.mul p q]

theorem on_smul {g g' : 𝔖} (p : Joins a b s) (f : ∀ t ∈ B.rows, g' t = t) (k : ∀ t, g' (R.site t) = R.site (g t)) : R.on c m a b (g • s) = spare g' • R.on c m a b s := by
  rw [on, R.smul p f k]; exact Matrix.ext fun i j => (congrArg (c.loc m) (map_smul A.ι ..)).trans ((R.isLocal p i j).loc_smul g')

def IsThick : Prop := ∀ (c : B.Cell tripleUltrafilter) (e : Deg H), ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ m a b s, a = e ∨ b = e → b = a + θ • 𝐡 → Joins a b s → IsUnit (Y.seq s) →
  Mx.rk (R.act a a 1) + Mx.rk (R.act b b 1) - 2 * Mx.rk (R.on c m a b s) ≤ ε

theorem exists_perm {g' : 𝔖} (f : ∀ t ∈ B.rows, g' t = t) : ∃ g : 𝔖, ∀ t, g' (R.site t) = R.site (g t) := by
  have k t : g' t ∈ Set.range R.site ↔ t ∈ Set.range R.site := by
    rw [R.range_site]; exact not_congr ⟨fun m => g'.injective (f _ m) ▸ m, fun m => (f t m).symm ▸ m⟩
  exact ⟨(Equiv.ofInjective _ R.site.injective).symm.permCongr (g'.subtypePerm k), fun t => by simp [Equiv.apply_ofInjective_symm]⟩

theorem lies {S : Set Site} (p : Joins a b s) (l : Lies S s) : Lies (B.rows ∪ R.site '' S) (R.act a b s) := by
  obtain ⟨T, sub, k, l⟩ := l.exists_countable
  refine ⟨B.rows ∪ R.site '' T, by gcongr, (B.countable.mono Set.subset_union_left).union (k.image _), fun g' f => ?_⟩
  obtain ⟨g, e⟩ := R.exists_perm fun t m => f t (.inl m)
  rw [← R.smul p (fun t m => f t (.inl m)) e, l.fixed fun t m => R.site.injective ((e t).symm.trans (f _ (.inr ⟨t, m, rfl⟩)))]

theorem act_zero (p : Grand.Limit.IsConvex a.1) (q : Grand.Limit.IsConvex b.1) : R.act a b 0 = 0 := by
  simpa using R.add (s := 0) (t := 0) ⟨p, q, fun _ => zero_mem _⟩ ⟨p, q, fun _ => zero_mem _⟩

theorem act_sum (p : Grand.Limit.IsConvex a.1) (q : Grand.Limit.IsConvex b.1) {s : α → I → Y.Ring} (k : ∀ i, Joins a b (s i)) (S : Finset α) :
    R.act a b (∑ i ∈ S, s i) = ∑ i ∈ S, R.act a b (s i) := by
  induction S using Finset.cons_induction with
  | empty => exact R.act_zero p q
  | cons i S _ ih => rw [Finset.sum_cons, Finset.sum_cons, R.add (k i) ⟨p, q, fun q => by rw [Finset.sum_apply]; exact sum_mem fun i _ => (k i).3 q⟩, ih]

end Inner

end FormsAsCovers.Summit.Prime
