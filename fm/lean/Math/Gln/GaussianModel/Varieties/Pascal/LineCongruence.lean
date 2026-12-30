import Gln.GaussianModel.Varieties.Pascal.LinesWithUnits
import Gln.GaussianModel.Varieties.Pascal.SplitPrimes
import Gln.GaussianModel.Varieties.Pascal.OperatorValues

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Places Filter Topology Finset RankTwoForms.Planes Real
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {M : Width τ} (F : Frame W M) {S : τ → Finset ℕ} {m : τ → ℕ} {n l : ℕ} {b η r : ℝ} {α : Type}

variable (W) in
def Congruent (m : τ → ℕ) (η : ℝ) (T : Set Site) (a a' : α → L.Map Unit Unit) : Prop := ∃ g g' c, Tame W g ∧ Tame W g' ∧ Tame W c ∧ On T g.graph ∧
  rk (1 - g * g' + num W (m ·) * c).range ≤ η ∧ ∀ j, ∃ u c, Tame W u ∧ Tame W c ∧ a j * g = u * a' j + num W (m ·) * c

theorem Congruent.rankMod [Finite α] {T} {P : α → Prop} {a a' : α → _} {e : L.Map α α} (h : Congruent W m η T (fun j : Subtype P => a j) (a' ·)) (adm : Adm fun i => (m i : Qbar))
    (ta : ∀ j, Tame W (a j)) (te : Tame W e) (off : On Tᶜ e.graph) (rest : ∀ j, ¬P j → a' j = a j ∧ On Tᶜ (a j).graph) :
    RankMod W m (diag a' * e) r → RankMod W m (diag a * e) (Nat.card α * η + r) := by
  rintro ⟨d, td, small⟩
  obtain ⟨g, g', c, tg, tg', tc, on, onto, h⟩ := h
  have (j : α) : ∃ u c, Tame W u ∧ Tame W c ∧ a j * g = u * a' j + num W (m ·) * c := (em (P j)).elim (h ⟨j, ·⟩) fun n =>
    ⟨g, 0, tg, .zero, by rw [(rest j n).1, mul_zero, add_zero]; exact commute_diag (On.indep_compl on (rest j n).2)⟩
  choose u k tu tk eq using this
  have tame {g : L.Map Unit Unit} (t : Tame W g) : Tame W (diag fun _ : α => g) := .diag fun _ => t
  refine ⟨_, ((((Tame.diag tu).mul td).add ((Tame.diag tk).mul te)).mul (tame tg')).add (((Tame.diag ta).mul te).mul (tame tc)).neg, ?_⟩
  replace eq : diag a * diag (fun _ => g) = diag u * diag a' + scalar α W (m ·) * diag k := congrArg diag (funext eq)
  replace onto : rk (1 - diag (fun _ => g) * diag (fun _ => g') + scalar α W (m ·) * diag fun _ => c).range ≤ Nat.card α * η := by
    grw [← onto, ← rk_pow]; refine rk_mono (Lin.Map.image_le_iff.2 fun x _ => ?_)
    exact Lin.Map.mem_preimage.2 (Lin.Sub.mem_pow.2 fun j => Lin.Map.mem_image.2 ⟨fun _ => x j, trivial, rfl⟩)
  have central (f : L.Map α α) := (commute_diag (indep_num (W := W) adm f.graph)).eq
  have comm := (commute_diag (On.indep_compl on off)).eq
  have rank (f g h : L.Map α α) : rk (f * g * h).range ≤ rk g.range := by
    simp only [Lin.Map.range, Lin.Map.mul_eq_comp, Lin.Map.image_comp]; grw [f.rk_image_le, le_top (a := h.image ⊤)]
  refine ((Lin.Map.rk_image_add_le ..).trans (add_le_add ((rank (diag a * e) _ 1).trans onto) ((rank (diag u) _ (diag fun _ => g')).trans small))).trans_eq' ?_
  unfold Lin.Map.range; congr 2
  simp only [scalar] at eq ⊢
  generalize diag (fun _ : α => g) = G, diag (fun _ : α => g') = G', diag (fun _ : α => c) = C at *
  linear_combination (norm := noncomm_ring) central (diag a * e) * C - diag a * comm * G' - eq * e * G' - central (diag u) * d * G'

theorem Congruent.alike [Sheaves L] [Places L] {T v} {a a' : α → _} (h : Congruent W m η T a a') (remote : Remote W v) (zero : HasValue (val v) (num W (m ·)) 0)
    (ta : ∀ j, Tame W (a j) ∧ a j * a j = a j) (ta' : ∀ j, Tame W (a' j)) (size : ∀ j, rk (a j).ker ≤ rk (a' j).ker + r) :
    Alike (r + η + η) (fun j => val v (a' j).ker) fun j => val v (a j).ker := by
  obtain ⟨g, g', c, tg, tg', tc, -, onto, h⟩ := h
  obtain ⟨G, hg⟩ := remote tg; obtain ⟨G', hg'⟩ := remote tg'; obtain ⟨C, hc⟩ := remote tc
  have kills {f : L.Map Unit Unit} {f'} (h : HasValue (val v) f f') {x} (m : x ∈ val v f.ker) : f' x = 0 := by
    simpa using (reduces_of_graph h).mapsTo (Y := ⊥) (by simp) x m
  refine (Alike.of_mapsTo (ε := 0) (δ := η) (t := r) G ?_ (fun j => (excess_eq_zero₂.2 fun x m => ?_).le) (by simpa)).mono (by simp)
  · have : val v (1 - g * g' + num W (m ·) * c).ker ≤ G.range := fun x m =>
      Lin.Map.mem_image.2 ⟨G' x, trivial, .symm (by simpa [sub_eq_zero] using kills ((Maass.Reduction.ValuationRanks.Valuations.HasValue.one.sub (hg.comp hg')).add (zero.comp hc)) m)⟩
    linarith [(val v).rk_eq (1 - g * g' + num W (m ·) * c).ker, rk_mono this, G.rk_ker_add_range, (1 - g * g' + num W (m ·) * c).rk_ker_add_range]
  obtain ⟨u, c, tu, tc, e⟩ := h j
  obtain ⟨A, ha⟩ := remote (ta j).1; obtain ⟨A', ha'⟩ := remote (ta' j); obtain ⟨U, hu⟩ := remote tu; obtain ⟨C, hc⟩ := remote tc
  have : HasValue (val v) (a j * g) (U * A' + 0 * C) := by rw [e]; exact (hu.comp ha').add (zero.comp hc)
  have : A (G x) = 0 := by simpa [kills ha' m] using congr($((ha.comp hg).unique this) x)
  simpa [this] using (Reduction.Reduces.id.sub (reduces_of_graph ha)).mapsTo (X := ⊤) (Y := (a j).ker) (by simp [← Lin.Map.mul_apply, (ta j).2]) (G x) (by simp)

def enlargeStep (η : ℝ) (m : Mark) : Mark := (m.1, m.1.elim (clamp m.2 + η) fun _ => max (clamp m.2 - 2 * η) 0)

def project (m : Mark) : L.Map Unit Unit := F.act fun i => matrixOf (M i) (check m.1 (M.len m.2 i))

variable [M.Linear]

theorem dist_enlargeStep (z : 0 ≤ η) (m) : dist (step F.toActs (enlargeStep η m)) (step F.toActs m) ≤ 2 * η := by
  obtain ⟨_ | _, t⟩ := m <;> rw [enlargeStep, dist_step_eq] <;> grind [clamp]

theorem enlargeStep_nonneg (z : 0 ≤ η) (m) : 0 ≤ (enlargeStep η m).2 := by obtain ⟨_ | _, t⟩ := m <;> grind [enlargeStep, clamp]

theorem project_mul {m} (z : 0 ≤ m.2) : project F m * project F m = project F m := by
  have a := (step_eq_check F m.1 (M.ratio_len z)).1
  rw [project, ← F.act_mul a a]; cases m.1 <;> simp [check, matrixOf_one_sub, sub_mul, mul_sub, remainder_mul]

theorem congruent_packing (giant : Grows (fun i => ∏ p ∈ S i, p ^ l) b) (prime : ∀ i, ∀ p ∈ S i, p.Prime) (d : ∀ᶠ i in τ.𝒰, n ∣ M i) (small : η ∈ Set.Icc 0 1)
    (deep : l ≤ η * n) (large : 1 ≤ η * n) (fit : ∀ᶠ i in τ.𝒰, ∀ p ∈ S i, (1 - η) * M i ≤ p * n ∧ p * n ≤ M i) (m : α → Mark)
    (split : ∀ j, ∀ x ∈ (m j).1, ∀ i, ∀ p ∈ S i, Splits p x) : Congruent W (fun i => ∏ p ∈ S i, p ^ l) η F.sites (fun j => project F (enlargeStep η (m j)))
      fun j => packing F d (matrixOf n (check (m j).1 ⌈clamp (m j).2 * n⌉₊)) := by
  have co {i p q} (a : p ∈ S i) (b : q ∈ S i) (n : p ≠ q) := (Nat.coprime_primes (prime i p a) (prime i q b)).2 n
  have lift (P : ∀ i, ℕ → Matrix (Fin (M i)) (Fin (M i)) ℤ) :
      ∃ G, Entries Adm G ∧ ∀ i, ∀ p ∈ S i, ∃ E : Matrix _ _ ℤ, G i = (P i p).map (↑) + (p : Qbar) ^ l • E.map (↑) := by
    choose x e using fun i u v => Ideal.exists_forall_sub_mem_ideal (I := fun p : S i => .span {(p ^ l : ℤ)})
      (fun p q n => (Ideal.isCoprime_span_singleton_iff ..).2 (co p.2 q.2 (by simpa)).isCoprime.pow) fun p => P i p u v
    refine ⟨fun i => .of fun u v => (x i u v % (∏ p ∈ S i, p ^ l : ℕ) : ℤ), fun y h => ?_, fun i p m => ?_⟩
    · obtain ⟨k, h⟩ := (h.mono (q := fun i => ∃ k : ℤ, (k % (∏ p ∈ S i, p ^ l : ℕ) : ℤ) = y i) fun i ⟨_, _, e⟩ => ⟨_, e⟩).choice
      refine (size_of_le (W := W) giant.lim (.of_forall fun i => ?_)).adm.congr h
      have pos := Int.natCast_pos.2 (giant.pos i)
      exact_mod_cast (abs_of_nonneg (Int.emod_nonneg (k i) pos.ne')).trans_le (Int.emod_lt_of_pos _ pos).le
    choose E e using fun u v => ((Int.modEq_iff_dvd.2 (Ideal.mem_span_singleton.1 (e i u v ⟨p, m⟩))).trans
      ((Int.mod_modEq _ (∏ p ∈ S i, p ^ l : ℕ)).of_dvd (mod_cast dvd_prod_of_mem (· ^ l) m)).symm).dvd
    exact ⟨.of E, Matrix.ext fun u v => (congrArg Int.cast (eq_add_of_sub_eq' (e u v))).trans (by simp)⟩
  have divide {a} (adm : Entries Adm a) (h : ∀ᶠ i in τ.𝒰, ∀ p ∈ S i, ∀ u v, ∃ y : localAt p, a i u v = p ^ l * y) :
      ∃ c, Tame W c ∧ F.act a = num W (fun i => (∏ p ∈ S i, p ^ l : ℕ)) * c := by
    have : Entries Adm fun i => ((∏ p ∈ S i, p ^ l : ℕ) : Qbar)⁻¹ • a i := fun y k => by
      obtain ⟨x, k⟩ := (k.mono (q := fun i => ∃ x, (∃ u v, a i u v = x) ∧ x / (∏ p ∈ S i, p ^ l : ℕ) = y i) fun i ⟨u, v, e⟩ => ⟨_, ⟨u, v, rfl⟩, (div_eq_inv_mul ..).trans e⟩).choice
      refine (adm_div (adm (k.mono fun _ => And.left)) giant.pos ?_).congr (k.mono fun _ => And.right)
      filter_upwards [h, k] with i h ⟨⟨u, v, e⟩, _⟩ p pp d
      obtain ⟨q, m, d⟩ := pp.prime.exists_mem_finset_dvd d
      obtain rfl := Nat.prime_eq_prime_of_dvd_pow pp (prime i q m) d
      obtain ⟨⟨y, k, c, int⟩, e'⟩ := h p m u v
      refine ⟨(∏ q ∈ (S i).erase p, q ^ l) * k, .mul_left (.prod_left fun q a => (co (mem_of_mem_erase a) m (ne_of_mem_erase a)).pow_left _) c, ?_⟩
      convert int using 1
      rw [← e, e', ← mul_div_assoc, div_eq_iff (Nat.cast_ne_zero.2 (giant.pos i).ne'), ← mul_prod_erase _ _ m]; push_cast; ring
    exact ⟨_, .act F this, by simp only [← act_smul F giant.adm this, smul_inv_smul₀ ((Nat.cast_ne_zero (R := Qbar)).2 (giant.pos _).ne')]⟩
  obtain ⟨G, g, eg⟩ := lift fun i => lucas (M i) n
  obtain ⟨G', g', eg'⟩ := lift fun i p => lucasIndexMatrix (M i) n p (M.len (1 - η) i)
  have poly : τ.Poly fun i => Fintype.card (Fin (M i)) := by simpa using M.poly
  have map {A : Type} [CommRing A] (φ : A →+* Qbar) {M p K} : (lucas M n p).map φ = lucas M n p ∧ (lucasIndexMatrix M n p K).map φ = lucasIndexMatrix M n p K := by
    constructor <;> ext <;> simp [lucas, lucasIndexMatrix]
  have int {M p K} := map (M := M) (p := p) (K := K) (Int.castRingHom _)
  simp only [Int.coe_castRingHom, forall_and, forall_const] at int; simp only [int.1, int.2] at eg eg'
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at large)
  obtain ⟨a, ker⟩ := step_eq_check F none (M.ratio_len (sub_nonneg.2 small.2))
  obtain ⟨c, tc, e⟩ := divide (((g.mul g' poly).add a).sub .one) <| by
    filter_upwards [d, fit] with i ⟨q, e⟩ fit p m u v
    obtain ⟨E, a⟩ := eg i p m; obtain ⟨E', b⟩ := eg' i p m
    have : lucas (M i) n p * lucasIndexMatrix (M i) n p (M.len (1 - η) i) = matrixOf (M i) (remainder (0 : Qbar) (M.len (1 - η) i)) := by
      rw [remainder_zero, e]; exact lucas_mul (by nlinarith [(fit p m).2]) (Nat.floor_le_of_le (by simpa using (fit p m).1))
    refine ⟨((lucas (M i) n p * E' + E * (lucasIndexMatrix (M i) n p (M.len (1 - η) i) + (p ^ l : ℤ) • E') : Matrix _ _ ℤ) u v : ℤ), ?_⟩
    rw [check, Option.elim, matrixOf_one_sub, ← this, a, b, add_sub_assoc, sub_sub_cancel_left]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, lucas, lucasIndexMatrix, Matrix.of_apply, smul_eq_mul, ← sum_neg_distrib, ← sum_add_distrib]
    rw [Subring.coe_intCast]; push_cast [mul_sum]; congr! 1; ring
  refine ⟨F.act G, F.act G', c, .act F g, .act F g', tc, F.on_act g, ?_, fun j => ?_⟩
  · have := F.act_add (((g.mul g' poly).add a).sub .one) .one
    simp only [sub_add_cancel, F.act_add (g.mul g' poly) a, F.act_mul g g', e, F.act_one] at this
    rw [show 1 - F.act G * F.act G' + _ = project F (none, 1 - η) by rw [project]; linear_combination (norm := abel) -this]
    have := (project F (none, 1 - η)).rk_ker_add_range
    rw [show (project F (none, 1 - η)).ker = _ from ker.symm] at this
    simp [rk_step, clamp, small.1, small.2] at this; linarith
  have a := (step_eq_check F (m j).1 (M.ratio_len (enlargeStep_nonneg small.1 (m j)))).1
  have b := (size_spread (W := W) (M := M) (1 - matrixOf n (check (m j).1 ⌈clamp (m j).2 * n⌉₊))).adm
  obtain ⟨c, tc, e⟩ := divide ((a.mul g poly).mul b poly) <| by
    filter_upwards [d, fit] with i ⟨q, e⟩ fit p mem
    obtain ⟨E, same⟩ := eg i p mem
    obtain ⟨lo, hi⟩ := fit p mem
    have pos := (prime i p mem).pos
    obtain ⟨o, eo, ok⟩ : ∃ o : Option (localAt p), o.map (Subring.subtype _) = (m j).1 ∧ o.elim (q * ⌈clamp (m j).2 * n⌉₊ ≤ M.len (enlargeStep η (m j)).2 i)
        fun b => (p : localAt p) ∣ b ^ p - b ∧ M.len (enlargeStep η (m j)).2 i ≤ p * (⌈clamp (m j).2 * n⌉₊ - l) := by
      obtain ⟨z, one⟩ := clamp_mem (m j).2
      rcases h : (m j).1 with _ | x <;> simp only [enlargeStep, h]
      · refine ⟨none, rfl, Nat.le_floor ?_⟩
        push_cast [e, Option.elim]; linear_combination (q : ℝ) * ((Nat.ceil_lt_add_one (a := clamp (m j).2 * n) (by positivity)).le + large)
      obtain ⟨a, b⟩ := split j x h i p mem
      refine ⟨some ⟨x, a⟩, rfl, ⟨⟨_, b⟩, Subtype.ext (mul_div_cancel₀ _ (by simpa using pos.ne')).symm⟩, Nat.floor_le_of_le (max_le ?_ (Nat.cast_nonneg _) |>.trans_eq' <| by
        rw [Option.elim, max_mul_of_nonneg _ _ (by simp), zero_mul])⟩
      have : (clamp (m j).2 - η) * n ≤ (⌈clamp (m j).2 * n⌉₊ - l : ℕ) := by
        have := le_tsub_add (b := ⌈clamp (m j).2 * n⌉₊) (a := l); rify at this; linarith [Nat.le_ceil (clamp (m j).2 * n)]
      rify at hi; rw [Nat.cast_mul]; grw [← this]; nlinarith [small.1]
    rw [same]; clear same; generalize M.len _ i = K at ok ⊢; revert E; rw [e, ← eo]; intro E u v
    obtain ⟨y, h⟩ := (check_lucas (prime i p mem) (by nlinarith) o ok u v).add
      (dvd_mul_right _ ((matrixOf _ (check o K) * E.map (↑) * spread _ (1 - matrixOf n (check o ⌈clamp (m j).2 * n⌉₊)) : Matrix _ _ (localAt p)) u v))
    refine ⟨y, .trans ?_ (congrArg (Subring.subtype _) h)⟩
    simp only [← map_check, ← (map (K := 0) (localAt p).subtype).1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    simp [-Subring.coe_subtype, -Subring.subtype_apply, Matrix.mul_apply, spread_eq, Matrix.one_apply, apply_ite (localAt p).subtype]
  refine ⟨_, c, (Tame.act F a).mul (.act F g), tc, ?_⟩
  rw [← e, F.act_mul (a.mul g poly) b, F.act_mul a g]
  change _ = _ * packing F d _ + _ * packing F d _
  rw [← mul_add, ← map_add, add_sub_cancel, map_one, mul_one]; rfl

end GaussianVarieties.Pascal
