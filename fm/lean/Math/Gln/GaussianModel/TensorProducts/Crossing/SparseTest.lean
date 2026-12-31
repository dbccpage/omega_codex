import Gln.GaussianModel.TensorProducts.Crossing.FirstTerm
import Gln.GaussianModel.TensorProducts.Crossing.SparserLattices
import Gln.GaussianModel.TensorProducts.Crossing.Labels
import Gln.GaussianModel.TensorProducts.Base.BandValues

noncomputable section
namespace GaussianTensorProducts.Cross
open Grand Grand.Limit Finset Theory _root_.GaussianTensorProducts.Cycle Real Site
open scoped Classical

variable {I P ι κ : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R B V α β : ι → ℝ} {𝒯 : Theory R P} {Z ϑ U ξ x E : ι → P → ℝ} {T : ι → Loc P} {t : ι → ℂ} {m : ℕ}
  {c : ι → P → Chain (m + 1)} {F : ι → GL (Fin (m + 1)) 𝔸 → ℂ} {ℓ j : ι → ℕ} {σ : Site 𝒯 Z ϑ} {C : Chart 𝒯 c V α U}

theorem bounded_nu {n} {L : ∀ i, Subs n (ℓ i) (j i)} (b : Bounded R fun i => (ℓ i : ℝ) ^ j i) (x : ∀ i, (L i).ι) : Bounded R fun i => ((L i).ν (x i) : ℂ) :=
  have k := b.comp fun y : Σ i, (L i).ι => y.1
  (Bounded.sum_many (f := fun i y => (L i).mu (x i) y * (L i).len y) ((b.pow (n * n)).of_nonneg (by simp) fun i => mod_cast (L i).card_le)
    (((k.pow _).of_abs_le fun y => (L y.1).abs_mu_le _ y.2).mul (k.of_nonneg (fun _ => Nat.cast_nonneg _) fun y =>
      mod_cast ((L y.1).le y.2).trans (Nat.lt_pow_self (L y.1).prime.one_lt).le))).ofReal.congr fun i => by rw [(L i).nu_eq]; rfl

structure Apart {n} (𝒯 : Theory R P) (c : ι → P → Chain n) (Z : ι → P → ℝ) (ℓ j : ι → ℕ) (α β : ι → ℝ) : Prop where
  obeys (i) : ∀ p ∈ 𝒯.good i, Obeys (c i p) (tau p)
  fibre (i p) : (c i p).zp (ℓ i) = Z i p ∧ zp (ℓ i) p = Z i p
  ne (i) : j i ≠ 0
  le (i) : ∀ p ∈ 𝒯.good i, 0 < Z i p → |α i - β i - j i * log (ℓ i)| + 7 / 12 < log (ℓ i)

theorem Apart.comp (h : Apart 𝒯 c Z ℓ j α β) (e : κ → ι) : Apart (𝒯.comp e) (c <| e ·) (Z <| e ·) (ℓ <| e ·) (j <| e ·) (α <| e ·) (β <| e ·) :=
  ⟨(h.1 <| e ·), (h.2 <| e ·), (h.3 <| e ·), (h.4 <| e ·)⟩

structure Runs (σ : Site 𝒯 Z ϑ) (C : Chart 𝒯 c V α U) (ℓ j : ι → ℕ) (β : ι → ℝ) (ξ : ι → P → ℝ) : Prop extends Apart 𝒯 c Z ℓ j α β where
  bounded : Bounded R V
  wide (i) : ℓ i ^ (j i + 1) ≤ V i
  under (i) : ∀ p ∈ 𝒯.good i, ϑ i p ≤ U i p
  small : σ.Small Z
  good : 𝒯.Good ξ
  lt {i p} : p ∈ σ.S i → Z i p < U i p
  eq {i p} : p ∈ σ.S i → ξ i p = begins (c i p) (C.frame i p)

namespace Runs
variable (h : Runs σ C ℓ j β ξ)
include h

theorem comp (e : κ → ι) : Runs (σ.comp e) (C.comp e) (ℓ <| e ·) (j <| e ·) (β <| e ·) (ξ <| e ·) :=
  ⟨h.1.comp e, h.bounded.comp e, (h.wide <| e ·), (h.under <| e ·), h.small.comp e, h.good.comp e, h.lt, h.eq⟩

theorem times (x : 𝒯.IsTest ϑ T) : Runs (σ.times x) C ℓ j β ξ := { h with small := h.small.times x }

theorem pos {i p} (o : p ∈ σ.S i) : 0 < U i p := (σ.pos o).trans_le (h.under i p (σ.good o))

theorem long {i p} (o : p ∈ σ.S i) (pr : (ℓ i).Prime) : At (c i p) (C.frame i p) ∧ Long (ℓ i) ((C.frame i p)⁻¹ • c i p) := by
  have d := C.during i p (σ.good o) (h.pos o)
  have e : ((C.frame i p)⁻¹ • c i p).zp (ℓ i) = Z i p := by simpa using (h.fibre i p).1
  exact ⟨d.1, pr, d.1.stays, e ▸ (σ.pos o).trans_le (σ.le i p (σ.good o)), by linarith [d.2, d.3, h.lt o]⟩

theorem bounded_pow (pr : ∀ i, (ℓ i).Prime) : Bounded R fun i => (ℓ i : ℝ) ^ j i :=
  h.bounded.of_nonneg (by simp) fun i => (pow_le_pow_right₀ (mod_cast (pr i).one_le) (by simp)).trans (h.wide i)

theorem gap {L : ∀ i, Subs (m + 1) (ℓ i) (j i)} (x : ∀ i, (L i).ι) (z : σ.Val Z (fun i => dv (ξ i) ^ m) t) :
    ∃ a, σ.Gap (m + 1) ξ a (fun i => (L i).len (x i) * t i) ∧ ∀ i, ∀ p ∈ σ.S i, a i p = subAge ((C.frame i p)⁻¹ • c i p) ((L i).sub (x i)) := by
  choose y g null e using fun k => C.flat h.bounded (fun i => (L i).short_ne (x i) k) fun i =>
    (h.wide i).trans' ((pi_norm_le_iff_of_nonempty _).2 fun a => by rw [FormsAsCovers.Tube.ι_apply, norm_eq_abs]; exact mod_cast (L i).abs_short_le (x i) k a)
  have long {i p} o := (h.long (p := p) o (L i).prime).2
  replace e {i p} (o : p ∈ σ.S i) (k) : ξ i p - y k i p = FormsAsCovers.Tube.age ((C.frame i p)⁻¹ • c i p) ((L i).short (x i) k) := by
    rw [e k i p (σ.good o) (h.pos o), h.eq o, enter_act (long o).stays ((L i).short_ne _ k), sub_sub_cancel]
  refine ⟨_, (gap_smith h.good z (c := fun k i => (L i).c (x i) k) (fun k => h.good.sub (g k)) (fun k => (lower_null (null k) σ.isCuttingDivisor_theta h.under).neg.congr (by simp [divisor_sub₂]))
    (fun i p o => ?_) (fun k => (h.bounded_pow fun i => (L i).prime).of_nonneg (by simp) fun i => ?_) (by simp) univ).congr (fun _ => rfl) (by simp [sum_mul]), fun i p o => ?_⟩
  · obtain ⟨k, z⟩ := (long o).exists_young _ (x i)
    simp only [e o]; exact (inf'_le_of_le _ (mem_univ k) z.le).antisymm (le_inf' _ _ fun _ _ => (long o).stays.age_nonneg _)
  · exact mod_cast (single_le_sum (by simp) (mem_univ k)).trans (((L i).le (x i)).trans (Nat.lt_pow_self (L i).prime.one_lt).le)
  obtain ⟨⟨k, z⟩, l⟩ := (long o).isLeast _ (x i)
  simp only [e o, mem_univ, ite_true, ← show ((C.frame i p)⁻¹ • c i p).zp (ℓ i) = Z i p by simpa using (h.fibre i p).1]
  exact (inf'_le_of_le _ (mem_univ k) z.le).antisymm (le_inf' _ _ fun k _ => l ⟨k, rfl⟩)

theorem one {L : ∀ i, Subs (m + 1) (ℓ i) (j i)} (x : ∀ i, (L i).ι) (z : σ.Val Z (fun i => dv (ξ i) ^ m) t) :
    ∃ a d, 𝒯.Good a ∧ σ.Val d (fun i => theta (dv (ξ i) - dv (a i) + dv (d i)) (dv (ξ i) - dv (a i)) (m + 1)) (fun i => (L i).ν (x i) * t i) ∧
      ∀ i, ∀ p ∈ σ.S i, a i p = subAge ((C.frame i p)⁻¹ • c i p) ((L i).sub (x i)) ∧ d i p = lasts ((C.frame i p)⁻¹ • c i p) ((L i).sub (x i)) := by
  obtain ⟨a, gap, e⟩ := (h.comp Sigma.fst).gap (L := (L ·.1)) (Sigma.snd (β := fun i => (L i).ι)) (z.comp _)
  have b := h.bounded_pow fun i => (L i).prime
  let f (y : Σ x : Σ i, (L i).ι, (univ : Finset (L x.1).ι)) : Σ i, (L i).ι := ⟨y.1.1, y.2⟩
  have s := Small.sum (σ := σ.comp fun x : Σ i, (L i).ι => x.1) (s := fun _ => univ) (W := fun x y p => (L x.1).mu x.2 y * a ⟨x.1, y⟩ p)
    (((b.comp _).pow ((m + 1) * (m + 1))).of_nonneg (by simp) fun x => mod_cast (L x.1).card_le)
    ((gap.1.comp f).const_mul (((b.comp _).pow _).of_abs_le fun y => (L y.1.1).abs_mu_le y.1.2 y.2))
  have sum {i p} (o : p ∈ σ.S i) (y) := ((h.long o (L i).prime).2.sum_lasts _ y).trans (e ⟨i, y⟩ p o).symm
  have d {i p} (o : p ∈ σ.S i) (x) : ∑ y, (L i).mu x y * a ⟨i, y⟩ p = lasts ((C.frame i p)⁻¹ • c i p) ((L i).sub x) := by
    simp only [← sum o]; exact (L i).inversion (V := ℝ) _ x
  exact ⟨_, _, gap.1.1.comp fun i => ⟨i, x i⟩, (mangoldt h.good b s (fun y p o => (sum_congr rfl fun w _ => d o w).trans (sum o y.2))
    (fun i p o x y u v => (L i).comparable ((d o x).symm.trans_ne u) ((d o y).symm.trans_ne v)) gap).comp fun i => ⟨i, x i⟩, fun i p o => ⟨e ⟨i, x i⟩ p o, d o _⟩⟩

theorem tau_eq {i p s} (o : p ∈ σ.S i) (pr : (ℓ i).Prime) (l : |s - β i| ≤ 1 / 4) :
    |position (C.frame i p) - s - j i * log (ℓ i)| < log (ℓ i) ∧ (tau p s ≠ 0 → tau p s = Z i p) := by
  have near : |position (C.frame i p) - s - j i * log (ℓ i)| < log (ℓ i) := by
    have a := C.near i p (σ.good o) (h.pos o); have b := h.le i p (σ.good o) ((σ.pos o).trans_le (σ.le i p (σ.good o)))
    generalize j i * log (ℓ i) = u at b; clear * - a b l; grind
  have lt : s < position (C.frame i p) := by nlinarith [abs_lt.1 near, Nat.one_le_cast_iff_ne_zero (α := ℝ).2 (h.ne i)]
  obtain ⟨-, -, a, b, d⟩ := h.long o pr
  rw [show ((C.frame i p)⁻¹ • c i p).zp (ℓ i) = zp (ℓ i) p by simp [h.fibre i p]] at b d
  exact ⟨near, fun z => by rw [tau_of_branch pr b (d.trans_le (duration_le (h.obeys i p (σ.good o)) a)) z lt.ne, (h.fibre i p).2]; simp [lt.le]⟩

variable (L : ∀ i, Frames (m + 1) (ℓ i) (j i)) (w : 𝒯.Weighs c B β x E F)
include w

theorem label (pr : ∀ i, (ℓ i).Prime) (y : ι → GL _ 𝔸) : 𝒯.Label ϑ fun i p => F i (C.frame i p * y i) :=
  lower_test (C.label (fun i => (h.wide i).trans' (one_le_pow₀ (mod_cast (pr i).one_le))) w.weights y) σ.isCuttingDivisor_theta h.under

theorem label_op : 𝒯.Label ϑ fun i p => (L i).op (F i) (C.frame i p) :=
  have k := h.comp fun a : Σ i, univ.filter ((L i).len · = j i) => a.1
  .sum_finset σ.isCuttingDivisor_theta (((h.bounded_pow fun i => (L i).prime).pow ((m + 1) * (m + 1))).of_nonneg (by simp) fun i => mod_cast (card_le_univ _).trans (L i).card_le)
    (.mul (.const (σ.comp _).isCuttingDivisor_theta (bounded_nu (L := fun a : Σ i, univ.filter ((L i).len · = j i) => (L a.1).1) (k.bounded_pow fun a => (L a.1).prime) (·.2.1))) (k.label (weighs_comp w _) (fun a => (L a.1).prime) _))

theorem val (test : 𝒯.IsTest ϑ fun i => first (m + 1) (fun p => weight (F i) (c i p)) (x i) (E i)) :
    ∃ t, σ.Val Z (fun i => first (m + 1) (fun p => weight (F i) (c i p)) (x i) (E i)) t ∧ σ.Val Z (fun i => lab (fun p => (L i).op (F i) (C.frame i p)) * dv (ξ i) ^ m) t := by
  have found {i p} (o : p ∈ σ.S i) (z : weight (F i) (c i p) ≠ 0) : ∃ y, (L i).len y = j i ∧ lasts ((C.frame i p)⁻¹ • c i p) ((L i).sub y) ≠ 0 ∧
      |position (C.frame i p) - j i * log (ℓ i) - β i| ≤ 1 / 3 := by
    obtain ⟨g, z, -, r, -⟩ := exists_lattice w (σ.good o) z
    obtain ⟨y, a, b, e⟩ := exists_lasts (h.long o (L i).prime).2 (L i) r (h.ne i) (h.tau_eq o (L i).prime (w.weights.short z)).1
    exact ⟨y, a, b, by rw [← e, sub_sub_cancel]; linarith [w.weights.short z]⟩
  have data {i p y} (o : p ∈ σ.S i) (len : (L i).len y = j i) (z : lasts ((C.frame i p)⁻¹ • c i p) ((L i).sub y) ≠ 0) :
      weight (F i) (c i p) = F i (C.frame i p * (L i).frame y) ∧ (weight (F i) (c i p) ≠ 0 → E i p = lasts ((C.frame i p)⁻¹ • c i p) ((L i).sub y) ∧
        x i p = ξ i p - subAge ((C.frame i p)⁻¹ • c i p) ((L i).sub y) + E i p) := by
    obtain ⟨a, e, d, f⟩ := at_sub (h.long o (L i).prime).1 (h.long o (L i).prime).2 (L i) z
    have same : weight (F i) (c i p) = F i (C.frame i p * (L i).frame y) := by
      by_contra ne
      refine ne (weight_at w (σ.good o) a ((Ne.ne_or_ne 0 ne).elim (fun z => ?_) fun z => by linarith [w.weights.short z]))
      rw [e, len]; exact (found o z).choose_spec.2.2
    refine ⟨same, fun z => ?_⟩
    rw [same] at z
    obtain ⟨u, v⟩ := w.eq i p (σ.good o) _ (by linarith [w.weights.short z]) ((w.height i).reaches (w.isCut.sharp.pos i p (σ.good o)).choose_spec a z)
    exact ⟨v.trans d, by rw [u, v, f, d, h.eq o]⟩
  let A (i) := {y // (L i).len y = j i}
  have b := h.bounded_pow fun i => (L i).prime
  have card : Bounded R fun i => (Fintype.card (A i) : ℝ) := (b.pow ((m + 1) * (m + 1))).of_nonneg (by simp) fun i => mod_cast (Fintype.card_subtype_le _).trans (L i).card_le
  have h' := h.comp (Sigma.fst (β := A))
  have label := (h'.label (weighs_comp w _) (fun a => (L a.1).prime) fun a => (L a.1).frame a.2).isTest
  obtain ⟨t, z⟩ := (h'.small.times label).exists_val ((IsTest.dv label.slim h'.good).pow m)
  obtain ⟨a, d, g, v, e⟩ := (h'.times label).one (L := fun a => (L a.1).1) (·.2.1) z
  replace v := v.of_times
  have u := Slim.abs v.1.1 ((σ.comp _).vertical v.1.1)
  have near := (σ.comp _).lives.mul (.cut u)
  have data' {y : Σ i, A i} {p} (o : p ∈ σ.S y.1) (l : 0 < |d y p|) := data o y.2.2 ((e y p o).2.symm.trans_ne (abs_pos.1 l))
  have lives := (lives_label w.label).comp (Sigma.fst (β := A))
  have tame := label.tame.sub (.mul (.cut label.slim) lives.tame) |>.mul (.cut u)
  have one := (near.mul (.of_tame (S := fun y => (σ.S y.1)ᶜ) tame fun y p _ o s => by
    replace o : p ∈ σ.S y.1 := not_not.1 o
    by_cases l : s < |d y p|; swap; · simp [cut_apply, l]
    obtain ⟨x, k⟩ := data' o (s.2.trans_lt l)
    by_cases z : weight (F y.1) (c y.1 p) = 0; · simp [z, show F y.1 ((C.comp _).frame y p * _) = _ from x.symm]
    simp [cut_apply, show F y.1 ((C.comp _).frame y p * _) = _ from x.symm, l.trans_eq (((congrArg _ (e y p o).2).trans (abs_of_nonneg lasts_nonneg)).trans (k z).1.symm)])).null
      fun _ _ _ o => o.2 o.1.1
  have two := cong_theta ((σ.comp _).cong (near.mul lives) ((h'.good.sub g).add v.1.1) (w.isCut.good.comp _) fun y p _ o => by
      obtain ⟨a, b⟩ := (data' o.1.1 o.1.2).2 o.2; rw [b, a, (e y p o.1.1).1, (e y p o.1.1).2]; rfl)
    ((σ.comp _).cong (near.mul lives) (h'.good.sub g) ((w.isCut.good.sub w.slim.1).comp _) fun y p _ o => by
      rw [((data' o.1.1 o.1.2).2 o.2).2, (e y p o.1.1).1, add_sub_cancel_right]; rfl) (m + 1)
  have total := Val.total test card <| v.replace <| v.1.null_on (v.2.sub (test.comp _)) u (.of_le fun _ _ _ => le_rfl) <| ((one.mul two.1).add two.null).congr fun y => by
    simp only [divisor_add₂, divisor_sub₂, first]
    have a := cut_mul_self (ϑ y.1); have b := cut_mul_self (|d y ·|)
    clear * - a b; grind
  have rest := Slim.posPart (σ.fibre.1.sub w.slim.1) (σ.fibre.2.sub w.slim.2)
  have last := (h.small.of_le rest.1 fun i p o => by have := w.slim.3 i p (σ.good o); clear * - this; grind).null_on test rest (.refl rest)
    (wall w h.obeys σ.fibre σ.lives fun i p _ o g z k => ((h.tau_eq o (L i).prime (w.weights.short z)).2 k).ge)
  refine ⟨_, (total.add_left last).move h.small ((lives_first w.label w.isCut.good _).mul_left (.cut σ.isCuttingDivisor_theta)) fun i p o z => ?_, ?_⟩
  · obtain ⟨y, len, ne, -⟩ := found o z
    obtain ⟨g, k, -, -, l⟩ := exists_lattice w (σ.good o) z
    replace l := l _ (h.obeys i p (σ.good o))
    rw [max_eq_left (sub_nonneg.2 (l.2.trans_eq ((h.tau_eq o (L i).prime (w.weights.short k)).2 (l.1.trans_le l.2).ne'))),
      Fintype.sum_eq_single ⟨y, len⟩ fun y' k => (e ⟨i, y'⟩ p o).2.trans (by_contra fun z => ?_), (e ⟨i, y, len⟩ p o).2.trans ((data o len ne).2 z).1.symm, add_sub_cancel]
    obtain l | l := (L i).comparable z ne
    exacts [((L i).len_lt (l.lt_of_ne (k <| Subtype.ext ·))).ne (len.trans y'.2.symm), ((L i).len_lt (l.lt_of_ne' (k <| Subtype.ext ·))).ne (y'.2.trans len.symm)]
  exact (h.small.total card (z.of_times.smul (c := fun y => (L y.1).ν y.2) (bounded_nu (L := fun a : Σ i, A i => (L a.1).1) (b.comp _) (·.2.1)))).congr (fun i => by
    simp only [Frames.op, label_sum, label_const_mul, sum_mul, smul_mul_assoc, mul_comm (dv _ ^ m)]
    exact (sum_subtype _ (by simp) fun y => ((L i).ν y : ℂ) • (lab (fun p => F i (C.frame i p * (L i).frame y)) * dv (ξ i) ^ m)).symm) (by simp)

theorem eqv (k : 𝒯.IsTest ϑ fun i => test (m + 1) (fun p => weight (F i) (c i p)) (x i) (E i)) :
    σ.Eqv Z (fun i => test (m + 1) (fun p => weight (F i) (c i p)) (x i) (E i)) fun i => lab (fun p => (L i).op (F i) (C.frame i p)) * dv (ξ i) ^ m := by
  have f := test_first k w.label w.isCut.good
  refine ⟨k, (h.val L w f).choose_spec.2.2, fun y => ?_⟩
  obtain ⟨t, a, b⟩ := (h.times y).val L w f
  have x := IsTest.dv σ.isCuttingDivisor_theta w.isCut.good
  refine ((a.sub b).of_times.add (h.small.kills_label ((test_rest x (x.sub (.dv σ.isCuttingDivisor_theta w.slim.1)) (m + 1)).mul y) w.label w.slim (fun _ _ _ => le_rfl) (.const 1)
    fun i p o z => ⟨rfl, ?_⟩)).congr (fun _ => by unfold test first; ring) (by simp)
  obtain ⟨g, k, -, -, l⟩ := exists_lattice w (σ.good o) z
  replace l := l _ (h.obeys i p (σ.good o))
  linarith [(h.tau_eq o (L i).prime (w.weights.short k)).2 (l.1.trans_le l.2).ne']

end Runs
end GaussianTensorProducts.Cross
