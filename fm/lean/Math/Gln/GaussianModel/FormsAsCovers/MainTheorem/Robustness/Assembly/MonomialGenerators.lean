import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.ApproximateAnnihilation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.LevelData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Skoda

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Summit.Robustness.Bridge Far.Halves Tests.Filtration Summit.Model.Over
open Grand.Variety (od ev emb lmul)
open scoped Grand.Volume
variable {P α : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {s : Finset (P → ℝ)} {A : P → ℝ}

theorem sections_le_iSup_skoda {v : α → P → ℝ} {s : Finset α} (ne : s.Nonempty) (c : ∀ i ∈ s, IsConvex (v i)) (a : IsConvex A) :
    Y.secs (A + (1 + s.card * (1 + d)) • s.sup' ne v) ≤ ⨆ i ∈ s, Y.secs (A + (s.card * (1 + d)) • s.sup' ne v + v i) := by
  induction ne using Finset.Nonempty.cons_induction generalizing A with
  | singleton i => exact le_iSup₂_of_le i (by simp) (le_of_eq (congrArg _ (by rw [Finset.sup'_singleton]; module)))
  | cons i s _ ne h =>
    rw [Finset.forall_mem_cons] at c
    have w : IsConvex (s.sup' ne v) := Finset.sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) c.2
    rw [Finset.sup'_cons ne, Finset.card_cons]
    rintro _ ⟨z, m, rfl⟩
    obtain ⟨x, p, y, q, rfl⟩ := Fibres.Finer.skoda (F := Y.all) (s := z) rfl a c.1 w 1 (1 + s.card * (1 + d)) (by convert (show z ∈ Y.all.sec _ from m) using 2; module)
    replace h := h c.2 (Divisors.add_mem a (convex_nsmul (Divisors.sup_mem c.1 w) (1 + d))) (IsCleared.sections_le_of_le (le_of_eq (by module)) ⟨y, q, rfl⟩)
    rw [map_add]
    refine add_mem (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (by simp) (IsCleared.sections_le_of_le (le_of_eq (by module)) ⟨x, p, rfl⟩))) (SetLike.le_def.1 ?_ h)
    refine iSup₂_le fun j m => le_iSup₂_of_le j (by simp [m]) (IsCleared.sections_le_of_le ?_)
    exact (le_add_of_nonneg_right (nsmul_nonneg (sub_nonneg.2 (le_sup_right (a := v i) (b := s.sup' ne v))) (s.card * (1 + d)))).trans_eq (by module)

theorem sections_vertex_power_steps [Fintype α] [Nonempty α] {v : α → P → ℝ} (c : ∀ i, IsConvex (v i)) {x y : ℕ → α → Y.Fn} (inv : ∀ t i, x t i * y t i = 1) (mem : ∀ t i, y t i ∈ Y.secs (-(t • v i)))
    (a : IsConvex A) {T J : ℕ} (t : Fin J → ℕ) (le : ∀ j, t j ≤ T) : letI V := Finset.univ.sup' Finset.univ_nonempty v; letI D := A + (Fintype.card α * (1 + d) * T) • V
    Y.secs (D + (∑ j, t j) • V) ≤ ⨆ w : Fin J → α, (Y.secs D).map (lmul Y.C (List.ofFn fun j => x (t j) (w j)).prod) := by
  induction J with
  | zero => exact fun z m => Submodule.mem_iSup_of_mem Fin.elim0 ⟨z, by simpa using m, one_mul z⟩
  | succ J h =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le 0)
    have := sections_le_iSup_skoda (Y := Y) (v := (t 0 • v ·)) Finset.univ_nonempty (fun i _ => convex_nsmul (c i) _) (Divisors.add_mem a (convex_nsmul
      (Finset.sup'_induction Finset.univ_nonempty v (fun _ a _ => Divisors.sup_mem a) fun i _ => c i) (Fintype.card α * (1 + d) * r + ∑ j : Fin J, t j.succ)))
    rw [show Finset.univ.sup' _ (t 0 • v ·) = t 0 • Finset.univ.sup' Finset.univ_nonempty v from (Finset.apply_sup'_eq_sup'_comp _ (f := v) (t 0 • ·) fun _ _ =>
      funext fun _ => by simp [mul_max_of_nonneg]).symm, Finset.card_univ] at this
    rw [Fin.sum_univ_succ]
    refine (IsCleared.sections_le_of_le (le_of_eq (by module))).trans (this.trans (iSup₂_le fun i _ z k => ?_))
    replace h := h (t ·.succ) (le ·.succ) (IsCleared.sections_le_of_le (le_of_eq (by module)) (mul_mem_sections_add (mem (t 0) i) k))
    rw [← one_mul z, ← inv (t 0) i, mul_assoc (x _ i)]
    refine (Submodule.mem_comap (f := lmul Y.C (x (t 0) i))).1 (SetLike.le_def.1 (iSup_le fun w => ?_) h)
    rintro _ ⟨z, k, rfl⟩; exact Submodule.mem_iSup_of_mem (Fin.cons i w) ⟨z, k, by simp [mul_assoc]⟩

theorem exists_steps {J N : ℕ} (pos : 0 < J) (le : J ≤ N) : ∃ (T : ℕ) (t : Fin (J + J) → ℕ), J * T ≤ N ∧ (∀ j, t j ≤ T) ∧ ∑ j, t j = N := by
  refine ⟨N / J, Fin.append (fun _ => N / J) fun j : Fin J => if j < N % J then 1 else 0, Nat.mul_div_le .., fun j => ?_, ?_⟩
  · cases j using Fin.addCases; · simp
    rw [Fin.append_right]; split_ifs; exacts [Nat.div_pos le pos, Nat.zero_le _]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  simp [Fin.card_filter_val_lt, (N.mod_lt pos).le, Nat.div_add_mod]

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P₀ : Type} [Divisors P₀] {d₀ : ℕ}
  [NeZero d] {X₀ : Summit.Model P₀ d₀} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Half X₀ X π} {Q : ℕ → P₀ → ℝ} {H : (convex P).Convex}

variable (half) in
def scalars : Submonoid X.self.Fn := FixedPoints.submonoid Laurent.Sym _ ⊓ (X.self.embed.comp (emb half.B.L (moved X₀ X half.change).F)).toRingHom.range.toSubmonoid

theorem exists_power {u} (h : half.Common u) (t : ℕ) : ∃ x ∈ scalars half, x ∈ X.self.secs (t • u) ∧ ∃ y ∈ X.self.secs (-(t • u)), x * y = 1 := by
  obtain ⟨-, n, ψ, ⟨a, e⟩, rfl⟩ := h
  exact ⟨_, ⟨fun g => by rw [← map_smul, (X.chart n).smul_x], a ^ t, congrArg X.self.embed ((map_pow _ a t).trans ((congrArg (· ^ t) e).trans (AddChar.map_nsmul_eq_pow _ t ψ).symm))⟩,
    IsCleared.sections_le_of_le (fun p => by simp) (Far.Halves.scalar_mem (t • ψ)), _, IsCleared.sections_le_of_le (fun p => by simp) (Far.Halves.scalar_mem (-(t • ψ))),
      by rw [← map_mul, ← AddChar.map_add_eq_mul]; simp⟩

theorem exists_generators [Fintype α] [Nonempty α] {v : α → P → ℝ} (h : ∀ i, half.Common (v i)) (N : ℕ) : letI V := Finset.univ.sup' Finset.univ_nonempty v; letI J := Fintype.card α * (1 + d)
    ∃ s : (Fin (J + J) → α) → X.self.Fn, (∀ w, s w ∈ scalars half ∧ s w ∈ X.self.secs (N • V)) ∧
      (J ≤ N → ∀ A, IsConvex (A - N • V) → X.self.secs (A + N • V) ≤ ⨆ w, (X.self.secs A).map (lmul _ (s w))) := by
  by_cases le : Fintype.card α * (1 + d) ≤ N; swap
  · exact ⟨0, fun _ => ⟨⟨smul_zero, 0, map_zero _⟩, zero_mem _⟩, (absurd · le)⟩
  obtain ⟨T, t, few, short, sum⟩ := exists_steps (by have := Fintype.card_pos (α := α); positivity) le
  choose x scalar mem y mem' inv using fun t i => exists_power (h i) t
  have c (i) := half.convex (h i).1
  refine ⟨fun w => (List.ofFn fun j => x (t j) (w j)).prod, fun w => ⟨list_prod_mem (List.forall_mem_ofFn_iff.2 fun _ => scalar ..), ?_⟩, fun _ A a => ?_⟩
  · have : SetLike.GradedMonoid X.self.secs := { one_mem := by simpa using emb_const_mem_sections (Y := X.self) 1, mul_mem := fun _ _ _ _ => mul_mem_sections_add }
    refine IsCleared.sections_le_of_le ?_ (SetLike.list_prod_ofFn_mem_graded (A := X.self.secs) _ _ fun j => mem (t j) (w j))
    rw [List.sum_ofFn, ← sum, Finset.sum_smul]; exact Finset.sum_le_sum fun j _ => nsmul_le_nsmul_right (Finset.le_sup' v (Finset.mem_univ _)) _
  obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le few
  have := sections_vertex_power_steps c inv mem' (Divisors.add_mem a (convex_nsmul (Finset.sup'_induction Finset.univ_nonempty v (fun _ a _ => Divisors.sup_mem a) fun i _ => c i) r)) t short
  rwa [sum, add_assoc (A - _), ← add_smul, add_comm r, ← e, sub_add_cancel] at this

variable (R : Rays half Q H) (B : half.AveragingModelData c.M.X Q) {F : Level → Type} [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] {U : Set (X.self.all.Alg H)}
  {Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H))} {N K k : ℕ} {pos : 0 < N} {𝓑 : Finset ℕ} {mem : ∀ t ∈ Finset.Icc 1 N, t * R.k ∈ 𝓑} {T : ℚ} {m : NNReal}

def Rays.IsToric (g : Level → Deg H) : Prop := ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (v : Level → α → P → ℝ) (t : Level → ℕ),
  Filter.Tendsto t levels .atTop ∧ ∀ q, (∀ i, half.Common (v q i)) ∧ (R.row R.k q - g q).1 = t q • Finset.univ.sup' Finset.univ_nonempty (v q)

set_option maxHeartbeats 800000 in
theorem Rays.clears {g} (toric : R.IsToric g) (small : ∀ᶠ q in levels, IsConvex (R.h q.1 + R.row R.k q + g q).1) (late : k + 2 ≤ K) (le : K ≤ N) :
    letI := B.consts; letI E := R.scene B F U Z N pos 𝓑 mem; ∀ D : Middle.Input E T m, (∀ q, ∀ s ∈ scalars half, s ∈ X.self.secs (R.row R.k q - g q).1 →
      D.Kills K q s) → D.Clears K k fun q => k • (R.h q.1 + R.row R.k q) + g q := fun D kills => by
  obtain ⟨α, _, _, v, t, top, h⟩ := toric
  choose s spec split using fun q => exists_generators (h q).1 (t q)
  refine ⟨_, inferInstance, fun w q => s q w, fun w q => ⟨?_, kills q _ (spec q w).1 ((h q).2 ▸ (spec q w).2)⟩, ?_⟩
  · obtain ⟨a, e⟩ := (spec q w).1.2; exact Eq.subst (motive := fun s => (B.nearlyExactPairing q.1.1).x s = (B.nearlyExactPairing q.1.1).pairing.y s) e ((B.weaves q.1.1).agree a)
  filter_upwards [small, top.eventually_ge_atTop (Fintype.card α * (1 + d))] with q small large x i
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le late
  replace split := split q large ((r + 2) • (R.h q.1 + R.row R.k q) + R.h q.1).1
  rw [← (h q).2] at split
  obtain ⟨y, e⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) ..).1 <| (split (by
    refine Set.mem_of_eq_of_mem ?_ (Divisors.add_mem small (Divisors.add_mem (convex_nsmul (A := (R.h q.1 + R.row R.k q).1) (R.isAmple q).nef r)
      (convex_nsmul (A := (R.h q.1).1) (R.ample q.1).nef 2)))
    generalize R.row R.k q = z; simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower]; module)).trans (iSup_mono fun w => le_iSup_of_le (Finset.mem_univ w) le_rfl)
      (IsCleared.sections_le_of_le (le_of_eq (by
        change ((k + 2 + r + 1) • (R.h q.1 + R.row R.k q) - (k • (R.h q.1 + R.row R.k q) + g q)).1 = _
        generalize R.row R.k q = z; simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower]; module)) ⟨_, value_mem i, rfl⟩)
  choose z mem eq using fun w => (y w).2
  choose z' mem val using mem
  refine ⟨fun w => X.self.all.of _ (z' w), fun w => of_mem .., .trans (Finset.sum_congr rfl fun w _ => ?_) ((map_sum ev ..).symm.trans (congrArg ev e))⟩
  rw [← eq, ← val]
  refine .trans (congrArg₂ (· * ·) (QuaternionForms.move_eq_self TestsBoundedBy.even (.of_fixed (S := ∅) (spec q w).1.1) nofun).symm (congrArg (ev <| X.self.fn ·) (value_of (X.self.sec_le ?_ (mem w)))))
    (map_mul ev ..).symm
  have read := (R.exists_regrade_reading q).choose_spec.2.1 k k.cast_nonneg
  rw [Nat.cast_smul_eq_nsmul] at read
  change _ ≤ ((((k + 2 + r + 1 : ℕ) : ℚ) : ℝ) • R.ω q.1 + R.row (max 1 (min (k + 2 + r) N) * R.k) q - (R.exists_regrade_reading q).choose (k • (R.h q.1 + R.row R.k q))).1
  rw [read, show max 1 (min (k + 2 + r) N) = k + 2 + r by omega]
  refine (le_add_of_nonneg_right (nsmul_nonneg (sub_nonneg.2 (R.le q.1).2.2) (r + 3))).trans_eq ?_
  simp only [Rays.row, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower]; push_cast; module

end FormsAsCovers.Summit.Robustness.Whole
