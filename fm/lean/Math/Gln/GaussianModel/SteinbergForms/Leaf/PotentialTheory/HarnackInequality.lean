import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.SmallComponents
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.LocalMaximumPrinciple

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open MvPolynomial (eval)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {n N : ℕ} [NeZero n] {α ι : Type} [Fintype ι] {B U V X Y Z : Set (Pt n)} {𝒯 𝓔 : Set (Pt n → Cl)} {σ : Pt n → ℝ} {E : ℝ}

def Cuts (U V : Set (Pt n)) (𝓔 : Set (Pt n → Cl)) : Prop := ∀ S T, ∀ W ⊆ V, Edge S W T → Edge S (W ∩ U) (T ∪ 𝓔)

theorem step {f : α → ι} {t : ι → Pt n → Cl} {H} {q : ℚ} {κ M x} (good : Good n N H) (p : 0 < q) (o : κ < pw (2 * q))
    (e : Edge {z | (∀ j, ‖t j z‖₊ ≤ 1) ∧ pw (2 * q) ≤ ‖eval (fun j => t (f j) z) H‖₊} V ∅) (s : Spanned V 𝒯 κ) (mem : ∀ j, t j ∈ 𝒯)
    (cut : Cuts U {z ∈ V | ∀ j, ‖t j z‖₊ ≤ 1} 𝓔) (r : ∀ W ⊆ V ∩ U, Peaks W σ E) (pos : 0 < E) (top : ∀ z ∈ U, σ z ≤ M)
    (m : x ∈ V ∩ U) (b : ∀ j, ‖t j x‖₊ ≤ 1) (big : pw q ≤ ‖eval (fun j => t (f j) x) H‖₊) : ∃ (𝒰 : Ultrafilter (Pt n)) (u : Fin (2 * n - 1) → _),
      (∀ i, u i ∈ range t ∪ 𝓔) ∧ Free 𝒰.1 u ∧ ∀ᶠ z in 𝒰, z ∈ U ∧ (∀ j, ‖t j z‖₊ ≤ 1) ∧ M - σ z ≤ 2 * (M - σ x) + 3 * E := by
  replace p : (0 : ℝ) < q := mod_cast p
  have one : κ < 1 := o.trans (by simpa using p)
  choose g a near using fun j => s.exists_analytic (mem j)
  have e₁ := e.all (finite_range t) (forall_mem_range.2 fun j => ⟨_, a j, fun z m => .of_le one_pos one (near j z m)⟩)
  simp only [forall_mem_range, empty_union] at e₁
  obtain ⟨G, a, k⟩ : ∃ G, Analytic V G ∧ ∀ z ∈ V, (∀ j, ‖t j z‖₊ ≤ 1) → Akin (pw (2 * q)) (eval (fun j => t (f j) z) H) (G z) :=
    ⟨_, analytic_mvPolynomial_eval (fun j => a (f j)) H, fun z m b => .of_lt ((good.near (fun _ => b _) one.le fun j => by simpa [b] using near (f j) z m).trans_lt o)⟩
  have e₂ := (cut _ _ _ .rfl e₁).ge (e := (G · / scalar (2 * q))) (.of_analytic (analytic_mono₂ (analytic_mul₂ a (analytic_const _)) fun _ m => m.1.1))
  simp only [nnnorm_div, nnnorm_scalar, one_le_div (negPower_pos _), Rat.cast_mul, Rat.cast_ofNat] at e₂
  set W := {z ∈ {z ∈ V | ∀ j, ‖t j z‖₊ ≤ 1} ∩ U | pw (2 * q) ≤ ‖G z‖₊}
  have same (z) (m : z ∈ W) : ‖eval (fun j => t (f j) z) H‖₊ = ‖G z‖₊ := (k z m.1.1.1 m.1.1.2).cases.resolve_right fun h => h.2.not_ge m.2
  have w : x ∈ W := ⟨⟨⟨m.1, b⟩, m.2⟩, (k x m.1 b).ge_iff.1 (big.trans' (negPower_anti (by linarith)))⟩
  obtain ⟨d, d₀, hd⟩ : ∃ d > 0, d * q = M - σ x + 2 * E := ⟨_, div_pos (by linarith [top x m.2]) p, div_mul_cancel₀ _ p.ne'⟩
  obtain ⟨𝒰, u, mem, free, h⟩ := r W (fun _ m => ⟨m.1.1.1, m.1.2⟩) _ (e₂.subset fun z ⟨m, _⟩ => ⟨m.1.1.2, same z m ▸ m.2⟩) _
    ((Harmonic.of_analytic (analytic_mono₂ a fun _ m => m.1.1.1) ⟨_, negPower_pos _, fun _ => And.right⟩).const_mul d) x w
  have lo := mul_le_mul_of_nonneg_left (neg_le_log₂ (same x w ▸ big)) d₀.le
  refine ⟨𝒰, u, fun i => (mem i).resolve_left fun k => ?_, free, h.mono fun z ⟨m, l⟩ => ⟨m.1.2, m.1.1.2, ?_⟩⟩
  · obtain ⟨z, one, m, l⟩ := ((free.eventually_norm i).and h).exists
    replace one : pw (2 * q) = ‖G z‖₊ := eq_of_div_eq_one (by simpa [k] using one)
    simp only [← one, log_negPower] at l; linarith [top z m.1.2]
  · linarith [mul_nonpos_of_nonneg_of_nonpos d₀.le (log_nonpos_of_le_one (same z m ▸ good.le fun _ => m.1.1.2 _))]

theorem spanned_uniform (b : Bounded B) (h : ∀ᶠ V in fine B, ∃ q < 1, Spanned V 𝒯 q) :
    (∃ q < 1, ∀ᶠ V in fine B, Spanned V 𝒯 q) ∧ ∃ R, ∀ t ∈ 𝒯, ∀ z ∈ B, ‖t z‖₊ ≤ R := by
  obtain ⟨s, f, a, m, e⟩ := exists_cover b h
  choose! q l h using fun V m => (a V m).2
  refine ⟨⟨f.toFinset.sup q, by simpa, e.mono fun W ⟨V, m, l⟩ => (h V m).subset l (Finset.le_sup (by simpa))⟩, ?_⟩
  suffices ∀ V ∈ s, ∀ᶠ R in atTop, ∀ t ∈ 𝒯, ∀ z ∈ V, ‖t z‖₊ ≤ R from
    (f.eventually_all.2 this).exists.imp fun R h t k z b => let ⟨V, u, v⟩ := subset_of_around m b; h V u t k z v
  intro V m
  obtain ⟨s, a, h⟩ := h V m
  filter_upwards [eventually_ge_atTop 1, s.eventually_all.2 fun b m => let ⟨C, h⟩ := exists_nnnorm_le_of_analytic (a b m); (eventually_ge_atTop C).mono
    (q := fun R => ∀ z ∈ V, ‖b z‖₊ ≤ R) fun _ l z m => (h z m).trans l] with R o b t k z v
  obtain ⟨g, k, h⟩ := h t k
  refine (le_max_right ..).trans ((Akin.of_le one_pos (l V m) (h z v)).max_eq.trans_le (max_le o ?_))
  exact Submodule.span_induction (p := fun g _ => ‖g z‖₊ ≤ R) (b · · z v) (by simp) (fun _ _ _ _ => nn_add_le) (fun c _ _ h => (nnnorm_mul_le_of_le c.2 h).trans_eq (one_mul R)) k

def scaled [DecidableEq ι] (i : ι) (c : Cl) (t : ι → Pt n → Cl) (j : ι) (z : Pt n) : Cl := (if j = i then c else 1) * t j z

theorem walk [DecidableEq ι] {P 𝒮 κ} {f : α → ι} (i : α) (b : Bounded B) (small : ∀ᶠ V in fine B, P V) (l : κ < 1) (span : ∀ V, P V → Spanned V 𝒯 κ)
    (split : ∀ᶠ S in genericPieceFilter f 𝒮, Splits B P S) : ∃ C ≥ (1 : ℝ), ∀ {U 𝓔 σ E M t}, 0 < E → (∀ z ∈ U, σ z ≤ M) →
      (∀ c (𝒰 : Ultrafilter _), ‖c‖₊ ≤ 1 → Free 𝒰.1 (fun j => scaled (f i) c t (f j)) → ∀ᶠ z in 𝒰, z ∈ U → ∃ y ∈ B ∩ U, σ y = σ z ∧ ∀ j, t j y = t j z) →
      (∀ j, t j ∈ 𝒯) → (∀ c, ‖c‖₊ ≤ 1 → scaled (f i) c t ∈ 𝒮) → (∀ V, P V → Cuts U {z ∈ V | ∀ j ≠ f i, ‖t j z‖₊ ≤ 1} 𝓔 ∧ ∀ W ⊆ V ∩ U, Peaks W σ E) →
      (∀ c (𝒰 : Ultrafilter _) (u : Fin (2 * n - 1) → _), ‖c‖₊ ≤ 1 → (∀ j, u j ∈ range (scaled (f i) c t) ∪ 𝓔) → Free 𝒰.1 u →
        (∀ᶠ z in 𝒰, z ∈ U ∧ (∀ j ≠ f i, ‖t j z‖₊ ≤ 1) ∧ M - σ z ≤ C * E) → Free 𝒰.1 fun j => scaled (f i) c t (f j)) →
      ∀ 𝒰 : Ultrafilter _, Free 𝒰.1 (fun j => t (f j)) → ¬∀ᶠ z in 𝒰, z ∈ U ∧ (∀ j, ‖t j z‖₊ ≤ 1) ∧ M - σ z ≤ 2 * E := by
  obtain ⟨-, R, bound⟩ := spanned_uniform b (small.mono fun V p => ⟨κ, l, span V p⟩)
  obtain ⟨N, κ', l', split⟩ := split
  obtain ⟨q, p, o⟩ : ∃ q > (0 : ℚ), max κ κ' < pw (2 * q) :=
    let ⟨q, a, b⟩ := exists_btwn (max_lt l l'); ⟨q / 2, by simpa using b, by convert a using 2; push_cast; ring⟩
  rw [max_lt_iff] at o
  obtain ⟨c, lt, pow⟩ : ∃ c : Cl, ‖c‖₊ < 1 ∧ ‖c‖₊ ^ (N + 1) = pw q :=
    ⟨scalar (q / (N + 1)), by simp only [nnnorm_scalar, powNeg_lt_one_iff]; positivity, by simp only [nnnorm_scalar, negPower_pow]; push_cast; field_simp⟩
  let d (j) := if j = f i then c else 1
  have le (j) : ‖c‖₊ ≤ ‖d j‖₊ ∧ ‖d j‖₊ ≤ 1 := by simp only [d]; split <;> simp [lt.le]
  have le' (k : ℕ) : ‖c ^ k‖₊ ≤ 1 := by simpa using pow_le_one' lt.le k
  obtain ⟨K, far⟩ := (Rigid.eventually_pow_lt lt R one_pos).exists
  have one (k : ℕ) : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by simp)
  refine ⟨4 ^ K * 2, by linarith [one K], fun {U 𝓔 σ E M t} pos top co mem sys cut stop 𝒰 free start => ?_⟩
  let T (k : ℕ) := scaled (f i) (c ^ k) t
  have slice {k z} (h : ∀ j, ‖T k j z‖₊ ≤ 1) (j) (e : j ≠ f i) : ‖t j z‖₊ ≤ 1 := by simpa [T, scaled, e] using h j
  have all (k) (hk : k ≤ K) : ∃ 𝒰 : Ultrafilter (Pt n), Free 𝒰.1 (fun j => T k (f j)) ∧ ∀ᶠ z in 𝒰, z ∈ U ∧ (∀ j, ‖T k j z‖₊ ≤ 1) ∧ M - σ z ≤ 4 ^ k * 2 * E := by
    induction k with
    | zero => rw [show T 0 = t by ext; simp [T, scaled]]; exact ⟨𝒰, free, by simpa only [pow_zero, one_mul] using start⟩
    | succ k ih =>
      obtain ⟨𝒰, free, h⟩ := ih (by omega)
      obtain ⟨H, good, split⟩ := split _ (sys _ (le' (k + 1)))
      obtain ⟨s, -, cover, start⟩ := split {z | (∀ j, ‖T (k + 1) j z‖₊ ≤ 1) ∧ pw (2 * q) ≤ ‖eval (fun j => T (k + 1) (f j) z) H‖₊} fun z m => m.imp_right o.2.trans_le
      obtain ⟨z, h, co, big⟩ := (h.and ((co _ 𝒰 (le' k) free).and ((good.mono N.le_succ).big free lt.le fun j => (le (f j)).1))).exists
      obtain ⟨y, m, same, inv⟩ := co h.1
      obtain ⟨V, u, v⟩ := cover m.1
      obtain ⟨u, edge⟩ := start V u
      have e (j) : T (k + 1) j y = d j * T k j z := by simp only [T, scaled, d]; split <;> simp [inv, pow_succ', mul_assoc]
      obtain ⟨𝒰, u, a, free, H⟩ := step good p o.1 edge (span V u).multiples (fun j => ⟨_, by split; exacts [le' _, by simp], _, mem j, rfl⟩)
        (fun S T W l => (cut V u).1 S T W fun z m => (l m).imp_right slice) (cut V u).2 pos top ⟨v, m.2⟩
        (fun j => by simpa [e] using mul_le_one' (le j).2 (h.2.1 j)) (by simpa only [e, ← pow] using big)
      have w : 2 * (M - σ y) + 3 * E ≤ 4 ^ (k + 1) * 2 * E := by rw [pow_succ]; nlinarith [one k, h.2.2]
      exact ⟨𝒰, stop _ 𝒰 u (le' _) a free (H.mono fun z h => ⟨h.1, slice h.2.1, h.2.2.trans (w.trans (by gcongr; simp))⟩), H.mono fun z h => ⟨h.1, h.2.1, h.2.2.trans w⟩⟩
  obtain ⟨𝒰, free, h⟩ := all K le_rfl
  obtain ⟨z, h, co, one⟩ := (h.and ((co _ 𝒰 (le' K) free).and (free.eventually_norm i))).exists
  obtain ⟨y, m, -, inv⟩ := co h.1
  exact far.not_ge (by grw [← one, ← bound _ (mem (f i)) _ m.1]; simp [T, scaled, inv])

structure IsSub (U : Set (Pt n)) (σ : Pt n → ℝ) (E : ℝ) : Prop where
  pos : 0 < E
  inv (γ : SL(n, ℚ_[ℓ])) (z) : σ (γ • z) = σ z
  bdd : BddAbove (σ '' U)
  peaks : ∀ W ⊆ U, Peaks W σ E

theorem IsSub.subset (h : IsSub U σ E) (l : V ⊆ U) : IsSub V σ E := ⟨h.pos, h.inv, h.bdd.mono (image_mono l), fun W k => h.peaks W (k.trans l)⟩

def Dom (𝒟 : Set (Pt n) → Set (Pt n) → Prop) : Prop := ∀ K, Bounded K → ∃ B, Bounded B ∧ ∃ C ≥ (0 : ℝ), ∀ U Y, 𝒟 U Y →
  ∀ σ E L, IsSub (B ∩ U) σ E → (∀ z ∈ B ∩ U, z ∈ Y → σ z ≤ L) → ∀ z ∈ K ∩ U, σ z ≤ L + C * E

namespace Dom
variable {𝒜 ℬ 𝒟 : Set (Pt n) → Set (Pt n) → Prop}

theorem trans (h : Dom 𝒜) (k : Dom ℬ) (H : ∀ U Z, 𝒟 U Z → ∃ Y, 𝒜 U Y ∧ ∀ z ∈ U ∩ Y, z ∉ Z → ∃ V X, ℬ V X ∧ z ∈ V ∧ V ⊆ U ∧ V ∩ X ⊆ Z) : Dom 𝒟 := fun K b => by
  obtain ⟨A, a, C, p, h⟩ := h K b
  obtain ⟨B, b, D, q, k⟩ := k A a
  refine ⟨_, a.union b, D + C, add_nonneg q p, fun U Z d σ E L s l z m => ?_⟩
  obtain ⟨Y, d, H⟩ := H U Z d
  refine (h U Y d σ E (L + D * E) (s.subset (by gcongr; simp)) (fun z m y => ?_) z m).trans_eq (by ring)
  by_cases o : z ∈ Z; · linarith [l z ⟨.inl m.1, m.2⟩ o, mul_nonneg q s.pos.le]
  obtain ⟨V, X, d, v, u, x⟩ := H z ⟨m.2, y⟩ o
  exact k V X d σ E L (s.subset (by gcongr; simp)) (fun z m y => l z ⟨.inr m.1, u m.2⟩ (x ⟨m.2, y⟩)) z ⟨m.1, v⟩

theorem cover (h : Dom ℬ) (H : ∀ U Z, 𝒟 U Z → ∀ z ∈ U, z ∉ Z → ∃ V X, ℬ V X ∧ z ∈ V ∧ V ⊆ U ∧ V ∩ X ⊆ Z) : Dom 𝒟 :=
  trans (𝒜 := fun _ Y => Y = univ) (fun K b => ⟨K, b, 0, le_rfl, by simp⟩) h fun U Z d => ⟨_, rfl, fun z m => H U Z d z m.1⟩

end Dom
end SteinbergForms.Leaf.Potential
