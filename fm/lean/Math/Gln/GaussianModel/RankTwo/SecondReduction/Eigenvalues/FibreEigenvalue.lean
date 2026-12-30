import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.ExtremeMinimiser
import Gln.GaussianModel.Foundations.Galois.Roots.Specialisation
import Gln.GaussianModel.MaassForms.RichFields.PointCalculus

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Set Equiv
open scoped ENNReal NNReal

variable {L N : Lin} {ι κ I : Type} [Finite ι] [Finite κ] {α β : I → Type} [∀ i, Finite (α i)] [∀ i, Finite (β i)] [Sited N]

def coranks [Ranked L] (w : I → ℝ≥0) (f : ∀ i, Mat (β i) (α i)) (A : ∀ i, L.Sub (α i)) : ℝ≥0∞ :=
  ∑' i, w i * .ofReal (Nat.card (β i) - rk ((A i).comap (f i)))

section
variable [Sited L]

variable (L) in
structure GoodSpace where
  N : Lin
  [sited : Sited N]
  φ : Lax L N
  good : Good φ

attribute [instance] GoodSpace.sited

theorem exists_ranks_eq (A : L.Sub ι) (g : Mat κ ι) : ∃ p : Σ m n, L.Sub (Fin n) × Mat (Fin m) (Fin n), p.1 = Nat.card κ ∧
    ∀ x : GoodSpace L, ranks x.φ p = rk ((x.φ A).comap g) := by
  let e := Finite.equivFin ι; let k := Finite.equivFin κ
  refine ⟨⟨_, _, A.reindex e, (Mat.pull e.symm).comp (g.comp (.pull k))⟩, rfl, fun x => ?_⟩
  rw [ranks, ← rk_reindex k]; congr 1; ext; simp

theorem exists_degenerate_le (w : I → ℝ≥0) (f : ∀ i, Mat (β i) (α i)) (A : ∀ i, L.Sub (α i)) :
    ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ coranks w f (fun i => φ (A i)) ≤ coranks w f A ∧
      ∀ {ι : Type} [Finite ι] {C : N.Sub ι}, expressions φ C → Free C := by
  choose p p₁ p₂ using fun i => exists_ranks_eq (A i) (f i)
  obtain ⟨x, le, extreme⟩ := exists_extreme (fun (x : GoodSpace L) j => .ofReal (j.1 - ranks x.φ j)) p w ⟨L, _, .id⟩ fun 𝒰 x v t => by
    obtain ⟨_, ⟨N, _, φ, h, rfl⟩, k⟩ := (isCompact_ranks L).ultrafilter_le_nhds' (𝒰.map fun i => ranks (x i).φ)
      (Ultrafilter.mem_map.2 (univ_mem' fun i => ⟨_, _, _, (x i).good, rfl⟩))
    exact ⟨⟨N, φ, h⟩, fun j => (tendsto_nhds_unique (ENNReal.tendsto_ofReal (((tendsto_pi_nhds (f := fun i => ranks (x i).φ)).1 k j).const_sub _))
      (tendsto_pi_nhds.1 t j)).le⟩
  have pos (x : GoodSpace L) (j : Σ m n, L.Sub (Fin n) × Mat (Fin m) (Fin n)) : 0 ≤ j.1 - ranks x.φ j := sub_nonneg.2 ((rk_le_card _).trans (by simp))
  have last (y z : GoodSpace L) {s t : ℝ} (s0 : 0 < s) (t0 : 0 < t) (l : ∀ j, (s + t) * ranks x.φ j ≤ s * ranks y.φ j + t * ranks z.φ j) :
      ranks y.φ = ranks x.φ := funext fun j => by
    refine sub_right_injective ((ENNReal.ofReal_eq_ofReal_iff (pos y j) (pos x j)).1 (congrFun (extreme y z
      ⟨.ofReal (s / (s + t)), .ofReal (t / (s + t)), by positivity, by positivity, ?_, fun j => ?_⟩) j))
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, div_self (by positivity), ENNReal.ofReal_one]
    · have := pos y j; have := pos z j
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      field_simp; linarith [l j]
  refine ⟨x.N, _, x.φ, x.good, by simpa [coranks, p₁, p₂, p₂ _ ⟨L, _, .id⟩] using le, ?_⟩
  clear le extreme pos p₁ p₂ p A f
  obtain ⟨N, φ, h⟩ := x
  dsimp only at last ⊢
  rintro ι _ _ ⟨α, β, _, _, A, g, f, rfl⟩ κ _ X d
  obtain rfl | hb := eq_or_ne X ⊥; · simp
  obtain rfl | ht := eq_or_ne X ⊤; · simp [mul_comm]
  obtain ⟨S, R, -, c, d, o, x⟩ := d.exists_countable
  obtain ⟨N₁, N₂, _, _, ψ₁, ψ₂, s, t, h₁, h₂, s0, t0, mean⟩ := exists_two_spaces c x hb ht
  have le j : (s + t) * ranks φ j ≤ s * ranks (ψ₁.comp φ) j + t * ranks (ψ₂.comp φ) j := by
    simp only [ranks, ← (mean _).1]; gcongr <;> exact Lax.comap_le ..
  have m₁ := h₁.comp h; have m₂ := h₂.comp h
  have e₁ := last ⟨_, _, m₁⟩ ⟨_, _, m₂⟩ s0 t0 le
  have e₂ := last ⟨_, _, m₂⟩ ⟨_, _, m₁⟩ t0 s0 fun j => by dsimp only; linarith [le j]
  have up {K : Lin} [Sited K] {ψ : Lax N K} (e : ranks (ψ.comp φ) = ranks φ) : rk (ψ ((φ A).comap g)) ≤ rk ((φ A).comap g) :=
    (rk_mono (ψ.comap_le ..)).trans (rk_eq_of_ranks e A g).le
  have down {K : Lin} [Sited K] {ψ : Lax N K} (e : ranks (ψ.comp φ) = ranks φ) (l : rk ((φ A).comap g) ≤ rk (ψ ((φ A).comap g))) :
      rk (((φ A).comap g).map f) ≤ rk (ψ (((φ A).comap g).map f)) := by
    have a := rk_eq_of_ranks e A g
    have b := rk_eq_of_ranks e (A.prod ⊥) (g.pair f)
    simp only [Lax.comp_apply, Lax.map_prod, Lax.map_bot, comap_pair_prod] at a b
    refine le_trans ?_ (rk_mono (ψ.map_le ..))
    rw [eq_of_le_of_rk_le (ψ.comap_le (φ A) g) (a.trans_le l)]
    linarith [rk_exact f ((φ A).comap g), rk_exact f ((ψ (φ A)).comap g)]
  have u₁ := up e₁; have u₂ := up e₂; have m := (mean ((φ A).comap g)).1
  have d₁ := down e₁ (le_of_mul_le_mul_left (by linear_combination t * u₂ - m) s0)
  have d₂ := down e₂ (le_of_mul_le_mul_left (by linear_combination s * u₁ - m) t0)
  rw [(mean _).2 (On.compl o d.symm)]; congr 1
  exact d₁.antisymm' (le_of_mul_le_mul_left (by linear_combination t * d₂ + (mean (((φ A).comap g).map f)).1) s0)

theorem exists_good_field_le (w : I → ℝ≥0) (f : ∀ i, Mat (β i) (α i)) (A : ∀ i, L.Sub (α i)) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (φ : Lax L Ω), Good φ ∧ coranks w f (fun i => φ (A i)) ≤ coranks w f A := by
  obtain ⟨N, _, φ, h, le, free⟩ := exists_degenerate_le w f A
  let P := expressions φ
  have m {ι : Type} [Finite ι] (A : L.Sub ι) : P (φ A) := ⟨ι, ι, ‹_›, ‹_›, A, 1, 1, by simp⟩
  have st {ι : Type} [Finite ι] (k) {C : N.Sub ι} : P C → P (perm k C) :=
    fun ⟨α, β, _, _, A, g, f, e⟩ => ⟨α, β, ‹_›, ‹_›, perm k A, g, f, by simp [← e, h.map_perm]⟩
  let _ : Tensor P.lin := { toSited := P.stableClassSited st, rk_tens := fun {_ _ _ _ S X Y} x y => by
                              rw [← P.rk_incl]; simpa [tens] using free (P.incl_mem X) ⟨S, (P.on_incl @st).2 x, (P.on_incl @st).2 y⟩ }
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := exists_complete P.lin
  let ψ : Lax L P.lin := ⟨fun A => P.toLin _ (m A), P.incl_eq_iff.1 (by simp), P.incl_eq_iff.1 (by simp), φ.le_comap⟩
  refine ⟨Ω, _, ‹_›, j.toLax.comp ψ, .comp ⟨j.map_perm, fun _ _ _ _ => rk_tens, by simp, by simp⟩
    ⟨fun g X => P.incl_eq_iff.1 (h.map_perm g X), fun _ _ _ _ => rk_tens, h.rk_eq, fun a b s i => P.incl_eq_iff.1 (h.map_sup a b s i)⟩, ?_⟩
  simp only [coranks, Lax.comp_apply, ← Hom.map_comap, Emb.rk_eq]; exact le

end

variable [Tensor L] {x : Galois.Point L N}
  (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ}, Indep X Y → rk ((x X).tens (x Y)) = rk X * rk Y)
include h

theorem sparse_value (A : L.Sub ι) : Sparse ∅ (x A) := by
  obtain ⟨T, t, o⟩ := exists_on A
  refine .of_off countable_empty t fun {κ _ X U} u off oX => ?_
  rw [empty_union] at oX
  cases isEmpty_or_nonempty ι
  · simp [show x A = ⊥ from bot_unique fun _ _ => Subsingleton.elim ..]
  have n := Nat.card_pos (α := ι)
  obtain ⟨p, ep⟩ : ∃ p : ℝ, rk A = Nat.card ι * p := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨c, ec⟩ : ∃ c : ℝ, rk ((x A).tens X) = Nat.card ι * c := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  rw [x.rk_eq, ep, ec, mul_assoc]; gcongr
  have step {M : Lin} [Sited M] {μ : Type} [Finite μ] {B : ℕ → M.Sub μ} (A : M.Sub ι) {m} (s : ∀ k, rk (sorted B m k) = Nat.card μ * binTail p m k)
      (h : ∀ k, rk ((sorted B m k).tens A) = rk (sorted B m k) * (Nat.card ι * p)) (B' : ℕ → M.Sub (μ × ι))
      (e : ∀ n, B' n = if n = m then A.right μ else (B n).left ι) : (∀ k, rk (sorted B' (m + 1) k) = Nat.card (μ × ι) * binTail p (m + 1) k) ∧
        ∀ k, sorted B' (m + 1) (k + 1) = (sorted B m (k + 1)).left ι ⊔ (sorted B m k).tens A := by
    have old k : sorted B' m k = (sorted B m k).left ι := by rw [left_sorted]; exact sorted_congr (fun n l => by simp [e, l.ne]) k
    refine ⟨?_, fun k => by rw [sorted_succ, old, old, e m, ite_eq_left rfl, tens]⟩
    rintro (_ | k); · simp
    have := rk_sup_add_inf (sorted B' m (k + 1)) (sorted B' m k ⊓ B' m)
    rw [← sorted_succ, ← inf_assoc, inf_eq_left.2 (sorted_antitone _ m k.le_succ), old, old, e m, ite_eq_left rfl, ← tens, ← tens, h, h, rk_left, s, s] at this
    rw [binTail_succ, Nat.card_prod]; push_cast; linear_combination this
  suffices ∀ m, ∃ (μ : Type) (_ : Finite μ) (_ : Nonempty μ) (B : ℕ → L.Sub μ), (∀ k, rk (sorted B m k) = Nat.card μ * binTail p m k) ∧
      (∀ k, sorted (fun n => x (B n)) m k = x (sorted B m k)) ∧ ∀ n < m, rk ((x (B n)).tens X) = Nat.card μ * c from
    le_of_sorted (nonneg_of_mul_nonneg_right (ep ▸ rk_nonneg A) (by positivity)) ((mul_le_iff_le_one_right (by positivity)).1 (ep ▸ rk_le_card A))
      fun m => let ⟨μ, a, b, B, s, e, q⟩ := this m; ⟨μ, a, b, fun n => x (B n), by simp [e, s], q⟩
  intro m
  induction m with
  | zero => exact ⟨Unit, inferInstance, inferInstance, fun _ => ⊥, by rintro (_ | k) <;> simp, by rintro (_ | k) <;> simp, by simp⟩
  | succ m ih =>
    obtain ⟨μ, _, _, B, s, e, q⟩ := ih
    obtain ⟨V, v, w⟩ := exists_on_family B
    obtain ⟨g, f, d⟩ := exists_copy u t v off
    have i k := On.indep ((On V).sorted (j := m) (k := k) fun n _ => w n) (On.image o g) d
    let B' n := if n = m then (perm g A).right μ else (B n).left ι
    obtain ⟨r₁, e₁⟩ := step (perm g A) s (fun k => by rw [rk_tens (i k), Emb.rk_eq, ep]) B' fun _ => rfl
    obtain ⟨r₂, e₂⟩ := step (B := fun n => x (B n)) (m := m) (x (perm g A)) (by simp [e, s]) (fun k => by rw [e, h (i k), Emb.rk_eq, ep, x.rk_eq])
      (fun n => x (B' n)) fun n => by dsimp [B']; split <;> simp
    refine ⟨μ × ι, inferInstance, inferInstance, B', r₁, fun k => (x.eq_of_ge ?_ (by rw [r₁, r₂])).symm, fun n l => ?_⟩
    · obtain _ | k := k; · simp
      rw [e₁, e₂, e, e, ← x.eq_of_le (X := (sorted B m k).tens (perm g A)) (Z := (x (sorted B m k)).tens (x (perm g A)))
        ((x.inf_le ..).trans (by simp [tens])) (by rw [h (i k), rk_tens (i k)]), ← Lax.map_left]
      exact x.sup_le ..
    · dsimp [B']; split
      · rw [Lax.map_right, x.map_perm, ← On.fixed oX f, ← Lax.map_right, ← perm_tens, Emb.rk_eq, ← top_tens, ← rk_reindex (.prodAssoc ..), tens_assoc]
        simp [ec, mul_assoc]
      · rw [Lax.map_left, Nat.card_prod, Nat.cast_mul, mul_comm _ (Nat.card ι : ℝ), mul_assoc, ← q n (by omega), ← rk_left,
          ← rk_reindex (⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩ : (μ × ι) × κ ≃ (μ × κ) × ι)]
        congr 1; ext; simpa [forall_and] using and_congr forall_comm forall_comm

theorem exists_eigenpoint (w : I → ℝ≥0) (f : ∀ i, Mat (β i) (α i)) (A : ∀ i, L.Sub (α i)) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (z : Galois.Point L Ω), coranks w f (fun i => z (A i)) ≤ coranks w f (fun i => x (A i)) ∧
      (∀ {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y}, x X ≤ (x Y).comap f → z X ≤ (z Y).comap f) ∧
      ∀ {ι : Type} [Finite ι] {X Y U V : L.Sub ι}, x U = x X ⊔ x Y → x V = x X ⊓ x Y → z U = z X ⊔ z Y := by
  let 𝒜 {ι : Type} [Finite ι] (A : N.Sub ι) := ∃ X, x X = A
  have lift {ι : Type} [Finite ι] {X : L.Sub ι} {S T : Set Site} (s : S.Countable) (t : T.Countable) (o : On S (x X)) (d : Disjoint T S) :
      ∃ (Y : L.Sub ι) (U : Set Site), x Y = x X ∧ U.Countable ∧ On (S ∪ U) Y ∧ Disjoint (S ∪ U) T := by
    obtain ⟨U, u, k, p⟩ := exists_on_union S X
    obtain ⟨g, f, k⟩ := exists_copy s u t k
    exact ⟨_, _, by rw [x.map_perm, On.fixed o f], u.image g, On.copy p f, (d.union_right k).symm⟩
  have comm : IsCommutative ∅ @𝒜 := ⟨fun {_ _ _ g} ⟨X, e⟩ _ => ⟨perm g X, by rw [x.map_perm, e]⟩, fun ⟨X, e⟩ => e ▸ sparse_value h X, by
    rintro ι κ _ _ _ _ S ⟨X, rfl⟩ ⟨Y, rfl⟩ a b
    obtain ⟨S, T, s, t, d, a, b⟩ := (On.indep a b (by simpa using disjoint_compl_right)).exists_countable
    obtain ⟨X', U, e, u, a, d⟩ := lift s t a d.symm
    obtain ⟨Y', V, e', -, b, d⟩ := lift t (s.union u) b d
    rw [← e, ← e', h (On.indep a b d.symm), x.rk_eq, x.rk_eq]⟩
  let T : Class N := comm.tight
  have st {ι : Type} [Finite ι] (g) {X : N.Sub ι} (x : T X) : T (perm g X) := fun _ _ A a i => by
    rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using x (comm.perm_mem (g := g⁻¹) a (by simp)) (by simpa using i.perm g⁻¹)
  let _ := T.stableClassSited st
  obtain ⟨y, e⟩ : ∃ y : Lax L T.lin, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), T.incl (y X) = x X :=
    have m {ι : Type} [Finite ι] (X : L.Sub ι) : T (x X) := fun _ _ _ b ⟨_, p, q⟩ => comm.rk_tens b ⟨X, rfl⟩ (On.inr p) (On.inr q)
    ⟨⟨fun X => T.toLin _ (m X), T.incl_eq_iff.1 (by simp), T.incl_eq_iff.1 (by simp), x.le_comap⟩, fun _ => rfl⟩
  have r {ι : Type} [Finite ι] (X : L.Sub ι) : rk (y X) = rk X := by rw [← T.rk_incl, e, x.rk_eq]
  have free {ι : Type} [Finite ι] (X : L.Sub ι) : Free (y X) := fun _ _ Y ⟨S, p, q⟩ => by
    rw [← T.rk_incl]; simpa [tens, e, r] using T.incl_mem Y ⟨X, rfl⟩ ⟨S, e X ▸ (T.on_incl @st).2 p, (T.on_incl @st).2 q⟩
  obtain ⟨Ω, _, _, φ, good, le⟩ := exists_good_field_le w f fun i => y (A i)
  refine ⟨Ω, inferInstance, ‹_›, ⟨⟨φ.comp y, fun X => (good.rk_eq (free X)).trans (r X)⟩, fun g X => ?_⟩, le.trans ?_,
    fun l => φ.le_comap (T.incl_le_iff.1 (by simpa only [Hom.map_comap, e] using l)), fun {_ _ X Y U V} s i => ?_⟩
  · exact (congrArg (φ ·) (T.incl_eq_iff.1 (by rw [T.incl_perm @st, e, e, x.map_perm]))).trans (good.map_perm g (y X))
  · simp only [coranks, ← T.rk_incl, Hom.map_comap, e, le_rfl]
  · have s : y U = y X ⊔ y Y := T.incl_eq_iff.1 (by simpa only [Hom.map_sup, e] using s)
    have i : y V = y X ⊓ y Y := T.incl_eq_iff.1 (by simpa only [Hom.map_inf, e] using i)
    exact (congrArg (φ ·) s).trans (good.map_sup (free X) (free Y) (s ▸ free U) (i ▸ free V))

end RankTwoForms.Eigen
