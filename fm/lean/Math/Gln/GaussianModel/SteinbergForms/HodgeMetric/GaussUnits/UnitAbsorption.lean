import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.LeastRank
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section

namespace SteinbergForms.Tame.Kernels

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (𝒦 : Kernels Y) (𝒲 : Ultrafilter 𝒦.Cell) (w : Weight Y.Pt)
  {a : Y.Pt → Bop K} {s s₀ s₁ t u c g m ε η δ S : ℝ} {U : Set Site}

structure Absorbs (s η u c ε S : ℝ) (a : Y.Pt → Bop K) : Prop where
  fits : Fits Y (u - (s + η)) a
  le {k} : NearUnit Y η η k → Off Y.sites k → ∀ᶠ ψ in 𝒲,
    (w fun y => gap (𝒦.deep ψ y u S) c (im Y (s + η) u a) (im Y s u (a * k))) ≤ ε * 𝒦.ν ψ

variable {𝒦 𝒲 w}

@[fun_prop] theorem bdd_gap {P ι : Type} [Finite ι] (T M N : P → K.Mod ι) (c) : Bdd fun y => gap (T y) c (M y) (N y) := bdd_gens ..

protected theorem Absorbs.perm (h : 𝒦.Absorbs 𝒲 w s η u c ε S a) (p : 0 ≤ η) {π : Equiv.Perm Site} (f : ∀ x ∈ Y.sites, π x = x) :
    𝒦.Absorbs 𝒲 w s η u c ε S (π • a) := by
  have f' (x) (m : x ∈ Y.sites) : π⁻¹ x = x := π.symm_apply_eq.2 (f x m).symm
  have e {x b} (k : Y.Acts (wt n x) (wt n u) b) : move π (im Y x u b) = im Y x u (π • b) := by
    rw [im, im, move_act, Lies.fixed (lies_Λ le_rfl x) f, op, Y.act_perm k.mem k.off f]
  refine ⟨⟨h.fits.1, h.fits.2.perm π, h.fits.3.perm f⟩, fun u o => (h.le (u.perm π⁻¹) (o.perm f')).mono fun ψ => (Weight.congr _ fun y => ?_).trans_le⟩
  refine .trans ?_ (gens_move π ..)
  rw [move_twist, Hom.map_sup, Lies.fixed (lies_deep le_rfl) f, e (h.fits.acts _ _), e ((h.fits.mul ⟨p, u.1.perm π⁻¹, o.perm f'⟩).acts _ _), smul_mul',
    smul_inv_smul, gap]

variable (w) in
theorem exists_absorbs (thin : ↑𝒲 ≤ 𝒦.thin) (pu : 0 < u) (l : s₀ < s₁) (su : s₁ ≤ u) (pε : 0 < ε) (pc : 0 < c) (pδ : 0 < δ) :
    ∃ η > 0, ∃ s ≥ s₀, s + η ≤ s₁ ∧ η ≤ δ ∧ ∃ᶠ S in atTop, ∃ a, NearUnit Y (u - (s + η)) δ a ∧ 𝒦.Absorbs 𝒲 w s η u c ε S a := by
  obtain ⟨τ, x, ⟨_, _⟩, kills, z, ⟨_, zx⟩, least⟩ := exists_share w thin pu l su (half_pos pε)
  simp only [Kills, not_forall, not_exists, not_and, ← Ultrafilter.eventually_not, not_le] at least
  obtain ⟨θ, pθ, C, pC, least⟩ := least
  obtain ⟨N, big⟩ := exists_lt_nsmul (mul_pos pc (half_pos pε)) (w.mass * C)
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (lt_min pθ (lt_min pδ (sub_pos.2 zx))) (N + 1)
  simp only [lt_min_iff] at small
  obtain ⟨_, _, _⟩ := small
  refine ⟨η, pη, ?_⟩
  by_contra! no
  have room {j} (h : j < N) : 0 ≤ j * η ∧ (j + 1) * η ≤ N * η := ⟨by positivity, by gcongr; exact_mod_cast h⟩
  obtain ⟨S, no, CS⟩ := ((eventually_all.2 fun j : Fin N => have ⟨_, _⟩ := room j.2
    no (x - (j + 1) * η) (by linarith) (by linarith) (by linarith)).and (eventually_ge_atTop C)).exists
  obtain ⟨b, hb, ob, ρb⟩ := kills η pη S (pC.le.trans CS)
  have fb : Fits Y (u - x) b := ⟨by linarith, hb.1, ob⟩
  let Φ (M ψ y) := len M (twist C (im Y x u b) ⊔ 𝒦.deep ψ y u S)
  have bdd {M} (h : M ≤ im Y x u b) (ψ) : Bdd (Φ M ψ) :=
    .of_mem fun y => ⟨len_nonneg .., len_le_mul_card pC (le_sup_of_le_left (twist_le_twist le_rfl h))⟩
  have chain (j) (h : j ≤ N) : ∃ A, NearUnit Y (j * η) (j * η) A ∧ Off Y.sites A ∧
      ∀ᶠ ψ in 𝒲, w (Φ (im Y (x - j * η) u (b * A)) ψ) ≤ (w.mass * C - j * (c * (ε / 2))) * 𝒦.ν ψ := by
    induction j with
    | zero =>
      refine ⟨1, by simpa using .one, .one, thin ((𝒦.exc_le pu).mono fun ψ l => ?_)⟩
      simpa [mul_assoc, mul_left_comm C] using w.mono (g := fun _ => C * 𝒦.ν ψ) (fun y => by
        simp only [Φ]
        grw [sup_comm, len_sup_twist_le _ _ pC, deep, gens_mono (fb.im_le x u) (le_sup_right (b := sub (𝒦.Z y ψ u))), Pure.generators_le_excess₂ _ _, span_lat, l]) (bdd le_rfl ψ)
    | succ j ih =>
      obtain ⟨A, hA, oA, ih⟩ := ih (by omega)
      obtain ⟨p, _⟩ := room h
      have e : x - (j + 1) * η + η = x - j * η := by ring
      have fA : Fits Y (j * η) A := ⟨p, hA.1, oA⟩
      have unit : NearUnit Y (u - (x - (j + 1) * η + η)) δ (b * A) := (hb.mul hA).mono
      have bad := mt (Absorbs.mk ⟨by linarith, unit.1, ob.mul oA⟩) (no ⟨j, h⟩ _ unit)
      simp only [e, not_forall, ← Ultrafilter.eventually_not, not_le] at bad
      obtain ⟨k, hk, ok, bad⟩ := bad
      have fk : Fits Y η k := ⟨pη.le, hk.1, ok⟩
      have l₁ := fb.mul_le fA (x - j * η) x u
      have l₂ := (fb.mul fA).mul_le fk (x - (j + 1) * η) (x - j * η) u
      push_cast
      refine ⟨A * k, (hA.mul hk).mono, oA.mul ok, ?_⟩
      filter_upwards [ih, bad, ρb, least _ ((hb.mul hA).mul hk).mono ((ob.mul oA).mul ok)] with ψ ih bad ρb least
      have b₁ := bdd l₁ ψ
      have b₂ := bdd (l₂.trans l₁) ψ
      have : (w fun y => c * gap (𝒦.deep ψ y u S) c (im Y (x - j * η) u (b * A)) (im Y (x - (j + 1) * η) u (b * A * k)) +
          Φ (im Y (x - (j + 1) * η) u (b * A * k)) ψ y) ≤
            w fun y => Φ (im Y (x - j * η) u (b * A)) ψ y + c * (𝒦.ρ ψ y x u S b - 𝒦.ρ ψ y z u C (b * A * k)) := by
        refine w.mono (fun y => (gap_le_len l₂ l₁ pc.le (fb.bounded x u) _ C).trans ?_) (.add (by fun_prop) b₂) (b₁.add (by fun_prop))
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.2 (le_trans (add_le_add le_rfl ?_)
          (gens_add_gens (twist_le _ pC) (l₂.trans l₁) _ (fb.bounded x u)))) pc.le)
        exact gens_mono (((fb.mul fA).mul fk).im_mono (by linarith)) (sup_le (twist_le_deep (fb.im_le x u) le_rfl) (deep_mono CS))
          ((fb.bounded x u).mono (l₂.trans l₁) le_sup_right)
      simp only [Weight.map_add, Weight.map_sub, Weight.const_mul] at this
      grw [← bad, ρb, ← least] at this
      rw [← mul_assoc]; linarith
  obtain ⟨A, hA, oA, k⟩ := chain N le_rfl
  obtain ⟨ψ, k, p⟩ := (k.and (thin 𝒦.pos)).exists
  exact (mul_neg_of_neg_of_pos (by simpa using big) p).not_ge
    ((w.nonneg (fun _ => len_nonneg ..) (bdd (fb.mul_le ⟨by positivity, hA.1, oA⟩ (x - N * η) x u) ψ)).trans k)

variable (𝒦) in
structure Stage (𝒰 : Ultrafilter ℕ) (t : ℝ) where
  I : Type
  l : Filter I
  [neBot : l.NeBot]
  (η s : I → ℝ)
  i : I → ℕ
  a : I → Y.Pt → Bop K
  ψ : I → 𝒦.Cell
  pos : 0 < t
  η_pos (p) : 0 < η p
  le (p) : t / 2 ≤ s p - η p
  fits (p) : Fits Y (3 / 4 * t - s p) (a p)
  off {U : Set Site} : U.Countable → ∀ᶠ p in l, Off U (a p)
  thin {P : ℝ → ℕ → ℝ → _ → _ → Prop} : (∀ η > 0, ∀ᶠ i in 𝒰, ∀ s a, ∀ᶠ ψ in 𝒦.thin, P η i s a ψ) → ∀ᶠ p in l, P (η p) (i p) (s p) (a p) (ψ p)

namespace Stage

attribute [instance] neBot

variable {𝒰 : Ultrafilter ℕ} (σ : 𝒦.Stage 𝒰 t)

def Absorbs (v : Y.Vertex) : Prop := ∀ (k : ℕ → Y.Pt → Bop K) (S : ℕ → ℝ), ∀ ε > 0, ∀ᶠ p in σ.l, NearUnit Y (σ.η p) (σ.η p) (k (σ.i p)) → Off Y.sites (k (σ.i p)) →
  (v.mean fun y => gap (𝒦.deep (σ.ψ p) y (3 / 4 * t) (S (σ.i p))) ε (im Y (σ.s p) _ (σ.a p)) (im Y (σ.s p - σ.η p) _ (σ.a p * k (σ.i p)))) ≤ ε * 𝒦.ν (σ.ψ p)

def Atom (g m : ℝ) : Prop := ∀ k : ℕ → Y.Pt → Bop K, ∀ᶠ p in σ.l, NearUnit Y (σ.η p) (σ.η p) (k (σ.i p)) → Off Y.sites (k (σ.i p)) →
  Y.gauss.mean.prob {y | len (im Y (t / 4) t (k (σ.i p) * σ.a p)) (𝒦.deep (σ.ψ p) y t 1) < g * 𝒦.ν (σ.ψ p)} ≤ m

end Stage

theorem Atom.exists_stage (h : 𝒦.Atom g m) (𝒰 : Ultrafilter ℕ) (pt : 0 < t) {J : Type} [Fintype J] (v : J → Y.Vertex) :
    ∃ σ : 𝒦.Stage 𝒰 t, σ.Atom g m ∧ ∀ j, σ.Absorbs (v j) := by
  obtain ⟨𝓕, thin, _, atom⟩ := h
  obtain ⟨𝒲, finer⟩ := 𝓕.exists_ultrafilter_le
  replace thin := finer.trans thin
  obtain ⟨δ, pδ, atom⟩ := atom (s := t / 4) (t := t) (by linarith) (by linarith)
  have pos (j : ℕ) : 0 < 1 / (j + 1 : ℝ) := by positivity
  choose η pη s ge le small h using fun j =>
    exists_absorbs (∑ j, (v j).mean) (s₀ := t / 2) (u := 3 / 4 * t) thin (by linarith) (by linarith) le_rfl (pos j) (pos j) (half_pos pδ)
  replace h (j S) (U : Set Site) : ∃ a, NearUnit Y (3 / 4 * t - (s j + η j)) (δ / 2) a ∧ (U.Countable → Off U a) ∧
      ∃ S' ≥ S, 𝒦.Absorbs 𝒲 (∑ j, (v j).mean) (s j) (η j) (3 / 4 * t) (1 / (j + 1)) (1 / (j + 1)) S' a := by
    obtain ⟨S', d, a, ha, h⟩ := frequently_atTop.1 (h j) S
    refine (em U.Countable).elim (fun c => ?_) fun c => ⟨a, ha, (absurd · c), S', d, h⟩
    obtain ⟨T, cT, on⟩ := Y.exists_on ha.1.mem
    obtain ⟨π, f, off⟩ := exists_copy Y.countable (cT.mono Set.sdiff_subset) c Set.disjoint_sdiff_right
    exact ⟨π • a, ha.perm π, fun _ y => (((on y).inter (h.fits.off y)).perm π).mono off.subset_compl_left, S', d, h.perm (pη j).le f⟩
  choose a unit off S' deep h using h
  have : Site.large.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h => (Site.exists_large h).imp fun _ => And.right
  have {α β : Type} {l : Filter α} {m : Filter β} [l.NeBot] [m.NeBot] : (l.curry m).NeBot :=
    (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
  refine ⟨⟨ℕ × ℕ × ℝ × Set Site × 𝒦.Cell, atTop.curry (.curry 𝒰 (atTop.curry (Site.large.curry 𝒲))), (η ·.1), fun p => s p.1 + η p.1, (·.2.1),
    fun p => a p.1 p.2.2.1 p.2.2.2.1, (·.2.2.2.2), pt, (pη ·.1), by simp [ge], fun _ => (h ..).fits, fun c => ?_, fun k => ?_⟩, fun k => ?_, fun j k S ε e => ?_⟩ <;>
    simp only [eventually_curry_iff]
  · exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => ⟨_, c, fun _ l k => Eventually.of_forall fun _ => (off _ _ _ k).mono l⟩
  · exact .of_forall fun j => (k _ (pη j)).mono fun _ k => .of_forall fun _ => .of_forall fun _ => thin (k ..)
  · refine .of_forall fun j => .of_forall fun i => .of_forall fun S => .of_forall fun U => ?_
    simp only [eventually_imp_distrib_left]
    exact fun u o => finer (atom _ ((u.mul (unit j S U)).mono (by linarith [ge j]) (by linarith [small j])) (o.mul (h ..).fits.off))
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e] with x l
  refine .of_forall fun i => (eventually_ge_atTop (S i)).mono fun T d => .of_forall fun U => ?_
  simp only [eventually_imp_distrib_left, add_sub_cancel_right]
  intro u o
  filter_upwards [(h x T U).le u o, thin 𝒦.pos] with ψ r p
  rw [Weight.sum_apply] at r
  refine le_trans ((v j).mean.mono fun y => ?_) (((Finset.single_le_sum (fun j _ => (v j).mean.nonneg fun _ => gens_nonneg ..) (Finset.mem_univ j)).trans r).trans
    (mul_le_mul_of_nonneg_right l (le_of_lt p)))
  have := (h x T U).fits.bounded (s x + η x) (3 / 4 * t)
  exact gens_mono (twist_le_twist l le_rfl) (sup_le_sup_left (deep_mono (d.trans (deep ..))) _) ((twist_within_iff.2 this).trans_le le_sup_right)

end SteinbergForms.Tame.Kernels
