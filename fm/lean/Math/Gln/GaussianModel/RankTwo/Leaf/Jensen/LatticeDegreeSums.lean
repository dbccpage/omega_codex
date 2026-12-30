import Gln.GaussianModel.RankTwo.Leaf.Jensen.Degree
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Finset

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι β : Type} [Finite ι] [Finite β] {α α' : Type*} {𝒜 : Line τ F}
  {𝓕 : Functions 𝒜} {A : Pt → F.Sub ι} {T : Pt → F.Sub Unit}

namespace Jensen
variable (V : Place 𝓕 K) (H : Heights 𝓕)

theorem ht_sup_pow {S} (f : 𝓕.Fn A) (g : 𝓕.Fn T) (a : ∀ z, On S (A z)) (t : ∀ z, On Sᶜ (T z)) :
    H.ht (fun z => A z ⊔ (T z).pow ι) ≤ corank T * H.ht A + target A * H.ht T := by
  refine .trans (.trans_eq' (H.comap (.pull (Equiv.prodPUnit ι)) (f.left.sup g.right)) (congrArg _ (funext fun z => ?_)))
    (by simpa [target, corank] using H.mul f g a t)
  refine (reindex_sup (Equiv.prodPUnit ι) ..).trans ?_
  congr 1 <;> ext <;> simp

variable [Complete F] [IsRich F]

theorem exists_shrink (f : 𝓕.Fn A) {M : β → K.Mod ι} (w : ∀ i j, M i ≲ M j) {q : ℝ} (p : 0 ≤ q) (l : q ≤ 1) : ∃ Q : F.Sub Unit, rk Q = 1 - q ∧
    H.ht (fun z => A z ⊔ Q.pow ι) ≤ q * H.ht A ∧ ∀ i j z, V.expAt (fun z => A z ⊔ Q.pow ι) (M i) (M j) z = q * V.expAt A (M i) (M j) z := by
  obtain ⟨⟨S, s, a⟩, T, t, m⟩ := And.intro f.exists_on (exists_lies_family M)
  obtain ⟨Q, r, o⟩ : ∃ Q : F.Sub Unit, rk Q = 1 - q ∧ On (S ∪ T)ᶜ Q := by
    obtain ⟨Q, -, -, -, r⟩ := rich_top.exists_between (N' := (⊥ : F.Sub Unit)) (N := ⊤) (t := 1 - q) (by simp) (by simp) le_top (by simpa) (by simpa)
    obtain ⟨g, o⟩ := (Functions.Fn.const (𝓕 := 𝓕) Q).exists_off (s.union t)
    exact ⟨_, by simpa, o 0⟩
  refine ⟨Q, r, by simpa [H.const, corank, r] using ht_sup_pow H f (.const Q) a fun _ => by sites, fun i j z => ?_⟩
  have := V.emb.on o; have := V.emb.on (a z)
  have e (i j) := len_smul_target (ball 0) (V.emb Q) (M i) (M j) (V.emb (A z)) ((w i j).trans_le le_sup_left) (by sites [m i, m j])
  simp only [ball_smul, twist_zero] at e
  simp only [Place.expAt_eq, Place.lenAt, V.emb.map_sup, Lax.map_pow, e]; simp [freeRk, r, mul_sub]

theorem vol_sup_of_inf {M N P : K.Mod ι} (w : M ≋ N) (e : M ⊓ P = N ⊓ P) : vol (M ⊔ P) (N ⊔ P) = vol M N := by simpa [e] using vol_split P M N w

theorem vol_inf_of_sup {M N P : K.Mod ι} (w : M ≋ N) (e : M ⊔ P = N ⊔ P) : vol (M ⊓ P) (N ⊓ P) = vol M N := by simpa [e] using vol_split P M N w

theorem vol_transport {R : K.Mod (ι ⊕ β)} {E' E M N B : K.Mod ι} {C P : K.Mod β} (i : GraphIso R E' E ⊥ C) (d : Disjoint C P) (m : M ≤ E) (n : N ≤ E)
    (b : E' ≤ B) (w : M ≋ N) : vol (R.relImage M ⊔ P ⊔ R.relImage B) (R.relImage N ⊔ P ⊔ R.relImage B) = vol (M ⊔ B) (N ⊔ B) := by
  have e (X) : R.relImage X ⊓ P = ⊥ := (d.mono_left i.relImage_le).eq_bot
  simp only [sup_right_comm _ P, ← i.relImage_sup m, ← i.relImage_sup n]
  rw [vol_sup_of_inf (by within) (by rw [e, e]), ← relImage_inf_source, ← relImage_inf_source _ (N ⊔ B), i.source,
    i.vol_relImage ⟨le_inf (le_sup_of_le_right b) i.le, inf_le_right⟩ ⟨le_inf (le_sup_of_le_right b) i.le, inf_le_right⟩ (by within),
    vol_inf_of_sup (by within) (by order)]

theorem approx_of_span {M : β → K.Mod ι} {Y c n l η} {W : β → Pt → ℝ} (f : 𝓕.Fn A) (s : ∀ i, span (M i) = V.emb Y) (o : ∀ i, core (M i) = ⊥)
    (w : ∀ i j, M i ≲ M j) (p : 0 ≤ c) (h : c * H.ht A ≤ n) (a : ∀ i j, ∀ᶠ z in l, |c * V.expAt A (M i) (M j) z - (W i z - W j z)| ≤ η) :
    V.Approx H n l η W := by
  obtain ⟨q, p', lt⟩ := exists_pos_mul_lt one_pos (Nat.card ι + 1 : ℝ)
  obtain ⟨Q, r, h', e⟩ := exists_shrink V H f w p'.le (by nlinarith [(Nat.card ι).cast_nonneg (α := ℝ)])
  have lt : exc Y (Q.pow ι) < 1 := (excess_mono₃ le_top le_rfl).trans_lt (by simp [exc, r]; linarith)
  obtain ⟨C, -, -, -, r⟩ := rich_top.exists_between (N' := (⊥ : F.Sub Unit)) (N := ⊤) (t := exc Y (Q.pow ι)) (by simp) (by simp) le_top (by simp) (by simp [lt.le])
  obtain ⟨D, -, d⟩ := rich_top.exists_isCompl (X := C) auxiliaryOperator_top
  obtain ⟨R, -, i⟩ := rich_top.exists_graphIso (E' := Q.pow ι) (E := Y ⊔ Q.pow ι) (F' := ⊥) (F := C) (by simp) (by simp) (by simp) (by simp) le_sup_right bot_le
    (by simp [r, exc])
  have b : 𝓕.Fn fun z => A z ⊔ Q.pow ι := by fun_prop
  have g : 𝓕.Fn fun z => R.relImage (A z ⊔ Q.pow ι) := by unfold relImage; fun_prop
  have k : H.ht (fun z => R.relImage (A z ⊔ Q.pow ι)) ≤ q * H.ht A :=
    (H.map _ (by fun_prop)).trans ((H.inf (by fun_prop) (by fun_prop)).trans (by simpa [H.const] using (H.comap _ b).trans h'))
  refine ⟨_, fun i => (sub (V.emb R)).relImage (M i) ⊔ lat (V.emb D), c / q, by positivity, g,
    sub_pos.2 ((g.rank_le (.of_forall fun _ => rk_mono i.relImage_le)).trans_lt (r ▸ lt)), ⟨fun j => ?_, fun j => ?_, fun i j => by within [w i j]⟩,
    by grw [k, ← h]; apply le_of_eq; field_simp, fun j k => (a j k).mono fun z a => ?_⟩
  · have : R.relImage Y ⊔ D = ⊤ := by rw [← relImage_sup_of_le_kernel Y i.kernel.ge, i.relImage_source, d.sup_eq_top]
    simpa [s] using congrArg (V.emb ·) this
  · simpa [o, relImage_bot] using congrArg (V.emb ·) i.slack
  · have m (j) : M j ≤ sub (V.emb (Y ⊔ Q.pow ι)) := span_le_iff.1 (by simp [s])
    replace i := (i.hom V.emb.toHom).hom sub
    rw [show sub (V.emb (⊥ : F.Sub Unit)) = ⊥ by simp] at i
    have := vol_transport i ((isCompl_hom (isCompl_hom d V.emb.toHom) sub).disjoint.mono_right (lat_le_sub _)) (m k) (m j)
      (B := sub (V.emb (A z ⊔ Q.pow ι))) (by simp) ⟨w k j, w j k⟩
    rwa [Place.expAt, Hom.map_relImage, Hom.map_relImage, this.trans (e j k z), ← mul_assoc, div_mul_cancel₀ _ p'.ne']

end Jensen

namespace Place.Degree
open Leaf.Jensen
variable [Complete F] [IsRich F] {V : Place 𝓕 K} {H : Heights 𝓕} {n n' : ℝ} {W W' : α → Pt → ℝ}

theorem of_span {M : α → K.Mod ι} {L : K.Mod ι} {Y} (f : 𝓕.Fn A) (s : span L = V.emb Y) (o : core L = ⊥) (w : ∀ i, M i ≋ L) :
    V.Degree H (H.ht A) fun i => V.expAt A (M i) L :=
  ⟨fun i j => (V.regular_expAt f _ _ (w i)).sub (V.regular_expAt f _ _ (w j)), fun e _ _ _ p => approx_of_span V H (M := fun i => M (e i)) f
    (fun _ => (w _).span_eq.trans s) (fun _ => (w _).core_eq.trans o) (fun _ _ => (w _).1.trans (w _).2) zero_le_one (by linarith) fun i j =>
      .of_forall fun z => by simp [← V.expAt_add A _ _ _ z ((w (e i)).trans (w _).symm) (w (e j)), p.le]⟩

theorem of_lattices {M : α → K.Mod ι} (f : 𝓕.Fn A) (w : ∀ i, M i ≋ ball 0) : V.Degree H (H.ht A) fun i => V.expAt A (M i) (ball 0) :=
  of_span (Y := ⊤) f (by simp) (by simp) w

theorem const (c : α → ℝ) : V.Degree H 0 fun i _ => c i := by
  have (t : ℝ) : vol (ball 0 : K.Mod Unit) (ball t) = t := by simpa using vol_twist_self t (ball 0 : K.Mod Unit)
  exact ((of_lattices (M := fun i => ball (c i)) (.const (⊥ : F.Sub Unit)) (by within)).mono (H.const _).le).congr (by simp [expAt, this])

theorem add (h : V.Degree H n W) (h' : V.Degree H n' W') : V.Degree H (n + n') fun i z => W i z + W' i z := by
  refine ⟨fun i j => by simpa only [add_sub_add_comm] using (h.regular i j).add (h'.regular i j), fun e l η t p => ?_⟩
  obtain ⟨⟨A, M, c, p, f, -, m, l, a⟩, B, N, d, p', g, -, m', l', b⟩ := And.intro (h.approx e t (half_pos p)) (h'.approx e t (half_pos p))
  have o : 0 < c + d + 1 := by positivity
  obtain ⟨Q, -, h, x⟩ := exists_shrink V H f m.comm (div_nonneg p o.le) ((div_le_one o).2 (by linarith))
  obtain ⟨R, -, k, y⟩ := exists_shrink V H g m'.comm (div_nonneg p' o.le) ((div_le_one o).2 (by linarith))
  replace f := f.sup (.const (Q.pow Unit)); replace g := g.sup (.const (R.pow Unit))
  refine approx_of_span V H (M := fun i => (M i).prod (N i)) (Y := ⊤) (f.prod g) (by simp [m.span, m'.span]) (by simp [m.core, m'.core])
    (fun i j => (m.comm i j).prod (m'.comm i j)) o.le ?_ fun i j => ((a i j).and (b i j)).mono fun z ab => ?_
  · unfold Lin.Sub.prod
    grw [H.inf (f.comap _) (g.comap _), H.comap _ f, H.comap _ g, h, k]; field_simp; linarith
  · specialize x i j z; specialize y i j z
    rw [expAt] at x y ⊢
    simp only [Lax.map_prod, ← Lin.Sub.prod_sup]
    rw [vol_prod _ _ _ _ (by within [m.comm i j, m.comm j i]) (by within [m'.comm i j, m'.comm j i]), x, y, mul_add]
    simp only [← mul_assoc, mul_div_cancel₀ _ o.ne']; grind only [abs_le]

theorem add_const (h : V.Degree H n W) (c : α → ℝ) : V.Degree H n fun i z => W i z + c i := by simpa using h.add (const c)

theorem sum {s : Finset α'} {n : α' → ℝ} {W : α' → α → Pt → ℝ} (h : ∀ k ∈ s, V.Degree H (n k) (W k)) :
    V.Degree H (∑ k ∈ s, n k) fun i z => ∑ k ∈ s, W k i z := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons k s _ ih => simpa only [sum_cons] using (h k (by simp)).add (ih (by grind))

end Place.Degree
end RankTwoForms.Leaf
