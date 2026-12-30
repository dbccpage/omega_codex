import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.ReductionRules.Excesses
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.ReductionRules.WordReductions
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Defs

noncomputable section

namespace FormsAsCovers.Blur.Thick.Rules
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent MulOpposite Matrix
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Contact (red)
open Grand.Variety (Consts emb)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F E J : Type} [OpField K] [OpField F] [Consts K F] [VField E] {ε δ : ℝ} {θ : Far.Pos} {S R T Λ : Set Site} {e : Equation F} {U C : Set F}

variable (K) in
structure Letter (e : Equation F) (Λ : Set Site) where
  p : K
  c : e.κ → e.ι → K
  idem : p * p = p
  lies : Lies Λ p
  off : Lies Λᶜ (Sum.elim e.a e.b)

namespace Letter
variable (l : Letter K e Λ)

open Classical in
def vec (i : e.ι) : e.ι ⊕ e.κ → K := Sum.elim (Pi.single i l.p) (-l.c · i)

def rel : (lin K).Sub (e.ι ⊕ e.κ) := Finset.univ.sup fun i => Converse.line (l.vec i)

theorem dot_vec {A : Type} [Ring A] (φ : K →+* A) (n : e.ι ⊕ e.κ → A) (i) : n ⬝ᵥ (φ <| l.vec i ·) = n (.inl i) * φ l.p - ∑ j, n (.inr j) * φ (l.c j i) := by
  classical
  simp [dotProduct, vec, Pi.single_apply, apply_ite φ, sub_eq_add_neg]

structure Holds (V : View K F E) (θ : Far.Pos) (ε : ℝ) (B : (lin E).Sub Unit) : Prop where
  rel : exc (red θ (linEmb V.κ l.rel)) (red θ (V.y (kerRow (Sum.elim e.a e.b)) ⊔ B.pow _)) ≤ ε * exc ⊤ B
  onto (θ : Far.Pos) : exc ⊤ (red θ (ran (V.κ l.p)) ⊔ red θ B) ≤ ε * exc ⊤ B

variable {l} {V : View K F E} {B : (lin E).Sub Unit}

theorem Holds.dim (h : l.Holds V θ ε B) (c : Λ.Countable) (o : Lies Λ B) (g : 𝔖) {n : e.ι ⊕ e.κ → F} (near : exc (kerRow (g • Sum.elim e.a e.b)) (kerRow n) ≤ ε) :
    V.Dim (halve θ) (.range n) (g '' Λ) (perm g B) (2 * ε + ε) (.range fun i => n ⬝ᵥ (emb K F <| g • l.vec i ·)) := by
  classical
  refine ⟨Set.range_subset_iff.2 fun _ => mem_span_range.2 ⟨_, rfl⟩, fun {τ} fit off => ?_⟩
  have mem (i) : n i ∈ span Kᵐᵒᵖ (.range n) := subset_span ⟨i, rfl⟩
  have lt : Lies (g '' Λ)ᶜ (τ <| n ·) := lies_pi.2 fun i => off _ ⟨_, ⟨i, rfl⟩, rfl⟩
  replace o : Lies (g '' Λ) (perm g B) := o.image g
  obtain ⟨r, u, p, lr, lu⟩ := exists_primitive ((V.excess_top_kerRow_le (n := g • Sum.elim e.a e.b) fun _ => one_dvd _).trans (rank_le_one _)) (c.image g)
    (V.y.on (on_kerRow (g.image_compl Λ ▸ l.off.image g)))
  obtain ⟨w, nw, dvd⟩ := p.exists_dvd (τ <| n ·)
  have int := v_dot (fun i => fit.int (mem i)) p.right
  have lG : Lies (g '' Λ)ᶜ ((τ <| n ·) ⬝ᵥ u) := (lies_prod.2 ⟨lt, lu⟩).of fun g e => by rw [smul_dot]; exact congr($(e).1 ⬝ᵥ $(e).2)
  generalize (τ <| n ·) ⬝ᵥ u = G at *
  have rel := h.rel
  rw [← Contact.excess_reduction_perm _ _ g, (perm g).map_sup, (perm g).map_pow, ← V.y.map_perm, perm_kerRow, show exc ⊤ B = exc ⊤ (perm g B) by simp [exc]] at rel
  have main := (faint_range_dotProduct_of_excess_le rel p.left ⟨_, o, lr⟩ p.ker.ge (x := fun i k => V.κ (g • l.vec i k)) (fun _ _ => V.int _) fun i => Converse.mem_smul.2 (by
    have := (linEmb V.κ).toLax.mono (Finset.le_sup (f := fun i => Converse.line (l.vec i)) (Finset.mem_univ i))
    simpa only [Pi.smul_def, map_smul, inv_smul_smul] using! Converse.line_le.1 ((Contact.linEmb_line ..).ge.trans this))).left ⟨_, o, lG⟩ int
  have rest := (Faint.of_dvd (θ := halve θ) (Z := .range fun i => τ (n i) - G * r i) (Set.forall_mem_range.2 fun i => by simpa using dvd (Pi.single i 1))).widen
    (Set.finite_range _) (Set.range_subset_iff.2 fun i => (integers E).sub_mem (fit.int (mem i)) ((integers E).mul_mem int (p.left i))) (On (g '' Λ)ᶜ).bot
    ((compl_compl (g '' Λ)).symm ▸ on_iff_lies.2 o) (Set.forall_mem_range.2 fun i => lies_sub (lt.apply i) (lies_mul lG (lr.apply i)))
  rw [bot_sup_eq, nw] at rest
  refine (main.add (rest.mono (le_trans (by gcongr; exact fit.le mem) ((V.y.toSpec.excess_spec_le ..).trans near)) subset_rfl)).subset ?_
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => op (𝒪.mk _ (V.int (g • l.vec i k))), rfl⟩, ?_⟩
  change G * _ + ∑ k, (τ (n k) - G * r k) * V.κ (g • l.vec i k) = τ (n ⬝ᵥ _)
  rw [fit.map_dot mem]; simp only [dotProduct, sub_mul, Finset.mul_sum, mul_assoc, Finset.sum_sub_distrib, add_sub_cancel]

end Letter

namespace Alphabet
variable {𝒜 : Alphabet K F J} {j : Option J}

variable (𝒜) in
def Spells (j : Option J) (e : Equation F) (ε : ℝ) : Prop := ∃ l : Letter K e (𝒜.Λ j), ∀ z ∈ 𝒜.pairs, ∃ θ, z.θ = halve θ ∧ l.Holds z.V θ ε (z.B j)

theorem Spells.exists_certificate_fresh_sites (h : 𝒜.Spells j e ε) (g : 𝔖) {n : e.ι ⊕ e.κ → F} (near : exc (kerRow (g • Sum.elim e.a e.b)) (kerRow n) ≤ ε) (s : S.Countable) (r : R.Countable)
    (off : Lies Rᶜ (g • Sum.elim e.a e.b)) : ∃ (π : 𝔖) (p : K) (c : e.κ → e.ι → K), Disjoint S (𝒜.sites [(j, π)]) ∧ Lies Rᶜ p ∧ Lies Rᶜ c ∧
      𝒜.Cert (.range n) [(j, π)] (3 * ε) {p} (.range fun i => n (.inl i) * emb K F p - ∑ k, n (.inr k) * emb K F (c k i)) := by
  obtain ⟨l, h⟩ := h
  obtain ⟨A, sub, a, on⟩ := (off.inter (g.image_compl _ ▸ l.off.image g)).exists_countable
  obtain ⟨T, t, lies⟩ := exists_lies (g • (l.p, l.c))
  obtain ⟨π, fix, d⟩ := Site.exists_move_off a (t.union ((𝒜.count j).image g)) ((s.union r).mono Set.sdiff_subset) Set.disjoint_sdiff_right
  rw [Set.image_union, Set.disjoint_union_right] at d
  have d' : Disjoint A (π '' (g '' 𝒜.Λ j)) := Set.disjoint_left.2 fun x m ⟨y, k, e⟩ => (sub m).2 (π.injective (e.trans (fix x m).symm) ▸ k)
  have eq : 𝒜.sites [(j, π * g)] = ⇑(π * g) '' 𝒜.Λ j := by simp [sites_cons]
  have word (z : Pair K F J) : z.word [(j, π * g)] = perm (π * g) (z.B j) := sup_bot_eq _
  replace lies := (lies.image π).mono (T := Rᶜ) (by have := d.1; clear * - this sub; tauto_set)
  rw [smul_smul] at lies
  refine ⟨π * g, (π * g) • l.p, (π * g) • l.c, by rw [eq, Equiv.Perm.coe_mul, Set.image_comp]; have := d.2; clear * - this d'; tauto_set, (lies_prod.1 lies).1, (lies_prod.1 lies).2, ?_⟩
  have dot (i) := (l.dot_vec ((emb K F).toRingHom.comp (MulSemiringAction.toRingHom 𝔖 K (π * g))) n i).symm
  rw [show (fun i => n (.inl i) * emb K F ((π * g) • l.p) - ∑ k, n (.inr k) * emb K F (((π * g) • l.c) k i)) = _ from funext dot]
  refine ⟨by simp, by simp, Set.finite_range _, .single (eq ▸ l.lies.image _), Set.range_subset_iff.2 fun _ => mem_span_range.2 ⟨_, rfl⟩, fun z m => ?_, fun z m => ?_⟩ <;>
    obtain ⟨θ, e, h⟩ := h z m
  · rw [eq, word, e]
    exact (h.dim (𝒜.count j) (𝒜.on z m j) _ (by rwa [mul_smul, on.fixed fix])).weaken (by linarith [(exc_nonneg ..).trans near])
  rw [word, Set.image_singleton]
  refine (onto_singleton_of_excess_le (ε := ε) (fun θ => ?_) (z.V.int _) (by rw [← map_mul, ← smul_mul', l.idem])).mono (by linarith [(exc_nonneg ..).trans near]) subset_span
  have := h.onto θ
  rwa [excess_top_reduction_sup, map_smul, ← perm_ran, Contact.excess_reduction_perm, show exc ⊤ (perm (π * g) (z.B j)) = exc ⊤ (z.B j) by simp [exc], ← excess_top_reduction_sup]

theorem lies_elim {ι κ : Type} {a : ι → F} {b : κ → F} (g : 𝔖) (h : Lies S (g • (a, b))) [Countable ι] [Countable κ] : Lies S (g • Sum.elim a b) :=
  lies_pi.2 (Sum.rec (lies_prod.1 h).1.apply (lies_prod.1 h).2.apply)

theorem exists_sites {α : Type} [MulAction 𝔖 α] [Nominal α] {x : α} (f : C.Finite) (h : ∀ c ∈ C, x ⫫ c) : ∃ T : Set Site, T.Countable ∧ Sits Tᶜ C ∧ Lies T x :=
  have := f.to_subtype; (pi_apart.2 fun c : C => (h c c.2).symm).exists_countable.imp fun _ h => ⟨h.1, fun c m => h.2.1.apply ⟨c, m⟩, h.2.2⟩

theorem Spells.step (h : 𝒜.Spells j e ε) (z : 0 ≤ ε) (u : U.Finite) (f : C.Finite) {g : 𝔖} {d : F} (a : ∀ c ∈ C, g • (e.a, e.b) ⫫ c)
    (le : {d} * Set.range (g • e.a) * C ⊆ span Kᵐᵒᵖ U) (le' : {d} * Set.range (g • e.b) * C ⊆ span Kᵐᵒᵖ U) :
    𝒜.Step U 0 1 (3 * ε) ({d} * Set.range (g • e.a) * C) ({d} * Set.range (g • e.b) * C) := by
  obtain ⟨T, t, off, on⟩ := exists_sites f a
  replace on := lies_elim g on
  have eq : Set.range (g • Sum.elim e.a e.b) = .range (g • e.a) ∪ .range (g • e.b) := Sum.range_eq _
  refine step_mul u (Set.finite_range _) f t (Set.forall_mem_range.2 on.apply) off (eq ▸ Set.subset_union_left) (eq ▸ Set.subset_union_right)
    (by rw [eq, Set.mul_union, Set.union_mul]; exact Set.union_subset le le') fun S R s r d => ?_
  replace on := on.mono d.subset_compl_left
  obtain ⟨π, p, c, dis, lp, lc, cert⟩ := h.exists_certificate_fresh_sites g (n := g • Sum.elim e.a e.b) (by simpa) s r on
  refine ⟨_, _, _, cert, le_rfl, List.countP_le_length, dis, Set.forall_mem_range.2 fun i => (lies_prod.2 ⟨on, lies_prod.2 ⟨lp, lc⟩⟩).of fun γ k => ?_, ?_⟩
  · generalize g • Sum.elim e.a e.b = n at k
    simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at k
    simp only [smul_sub, Finset.smul_sum, smul_mul', ← map_smul, k]
  rintro _ ⟨i, rfl⟩ p rfl
  exact Set.mem_of_eq_of_mem (sub_add_cancel ..).symm (add_mem (subset_span (.inl ⟨i, rfl⟩)) (sum_mem fun k _ => mul_emb (subset_span (.inr ⟨k, rfl⟩)) _))

variable {t t' a : F} {g : 𝔖} {l : List 𝔖}

variable (t t') in
def fewer (l : List 𝔖) : ℕ → Set F
  | 0 => ∅
  | m + 1 => ball t t' l m

theorem fewer_cons : ∀ m, fewer t t' (g :: l) (m + 1) = {g • t'} * fewer t t' l (m + 1) ∪ {g • t} * fewer t t' l m
  | 0 => by simp [fewer, ball]
  | _ + 1 => rfl

theorem fewer_mono : ∀ l m, fewer t t' l m ⊆ fewer t t' l (m + 1)
  | _, 0 => Set.empty_subset _
  | [], _ + 1 => by simp [fewer, ball]
  | _ :: l, m + 1 => by rw [fewer_cons, fewer_cons]; gcongr <;> exact fewer_mono ..

variable (t t') in
def full (l : List 𝔖) : Set F := (l.map fun g => {g • t, g • t'}).prod

theorem fewer_subset : ∀ l m, fewer t t' l m ⊆ full t t' l
  | _, 0 => Set.empty_subset _
  | [], _ + 1 => by simp [fewer, ball, full]
  | _ :: l, m + 1 => by rw [fewer_cons]; exact Set.union_subset (Set.mul_subset_mul (by simp) (fewer_subset ..)) (Set.mul_subset_mul (by simp) (fewer_subset ..))

theorem full_subset : ∀ l, full t t' l ⊆ fewer t t' l (l.length + 1)
  | [] => by simp [fewer, ball, full]
  | _ :: l => by
    rw [fewer_cons]
    exact Set.mul_subset_iff.2 fun x m y k => m.symm.imp (Set.mul_mem_mul · (fewer_mono _ _ (full_subset l k))) (Set.mul_mem_mul · (full_subset l k))

theorem prod_mem : ∀ l : List 𝔖, (l.map (· • t)).prod ∈ full t t' l
  | [] => rfl
  | _ :: l => Set.mul_mem_mul (.inl rfl) (prod_mem l)

theorem finite_full : ∀ l, (full t t' l).Finite
  | [] => Set.finite_one
  | _ :: l => .mul (by simp) (finite_full l)

theorem sits_pair (h : Lies S (g • (t, t', a))) : Sits S {g • t, g • t'} := (Sits.single (lies_prod.1 h).1).union (.single (lies_prod.1 (lies_prod.1 h).2).1)

theorem sits_full : ∀ {l : List 𝔖}, (∀ g ∈ l, Lies S (g • (t, t', a))) → Sits S (full t t' l)
  | [], _ => .one
  | _ :: _, h => have h := List.forall_mem_cons.1 h; (sits_pair h.1).mul (sits_full h.2)

theorem exists_lies_list {α β : Type} [MulAction 𝔖 α] [MulAction 𝔖 β] [Nominal β] {x : α} {y : β} (h : ∀ g ∈ l, y ⫫ g • x) :
    ∃ T : Set Site, T.Countable ∧ Lies Tᶜ y ∧ ∀ g ∈ l, Lies T (g • x) :=
  have := l.finite_toSet.to_subtype; (pi_apart.2 fun g : {g | g ∈ l} => (h g g.2).symm).symm.exists_countable.imp fun _ h => ⟨h.1, h.2.1, fun g m => h.2.2.apply ⟨g, m⟩⟩

theorem excess_kerRow_le_norm_sub (g : 𝔖) (a t t' : F) :
    exc (kerRow (g • Sum.elim (fun _ : Unit => a) (1 : Unit → F))) (kerRow (Sum.elim (fun _ => g • t) fun _ => g • t')) ≤ ‖t - t' * a‖ := by
  refine (excess_kerRow_le_norm fun x m => ⟨x (.inl ()), ?_⟩).trans_eq (rank_smul g _)
  have : x (.inr ()) = -(g • a * x (.inl ())) := eq_neg_of_add_eq_zero_right (by simpa [dotProduct] using mem_kerRow.1 m)
  simp [dotProduct, this, smul_sub, sub_mul, mul_assoc, ← sub_eq_add_neg]

theorem Spells.powers {j : J} (h : 𝒜.Spells j (.single a) ε) (near : ‖t - t' * a‖ ≤ ε) (apart : l.Pairwise fun g h => g • (t, t', a) ⫫ h • (t, t', a)) (s : S.Countable)
    (r : R.Countable) (off : ∀ g ∈ l, Lies Rᶜ (g • (t, t', a))) : ∃ (w : _) (D Z : ℕ → _), w.length = l.length ∧ w.countP (·.1.isNone) = 0 ∧ Disjoint S (𝒜.sites w) ∧
      (∀ k, Sits Rᶜ (Z k)) ∧ (∀ k, 𝒜.Cert (full t t' l) w (2 ^ l.length * (6 * ε) ^ k) (D k) (Z k)) ∧
      ∀ i k m, i + k = m + 1 → ∀ p ∈ D i, (l.map (· • t)).prod * emb K F p ∈ span Kᵐᵒᵖ (Z k ∪ fewer t t' l m) := by
  have e0 := (norm_nonneg _).trans near
  have zero {l : List 𝔖} {w δ D Z} (h : 𝒜.Cert (full t t' l) w δ D Z) : 𝒜.Cert (full t t' l) w (2 ^ l.length * (6 * ε) ^ 0) ∅ (full t t' l) :=
    .weaken ⟨h.apart, Set.finite_empty, finite_full l, .empty, subset_span, fun _ _ => .weaken (.one subset_span) (by simp), fun _ _ => .none⟩ (by simpa using one_le_pow₀ one_le_two)
  induction l generalizing S R with
  | nil =>
    have c (k : ℕ) : 𝒜.Cert (full t t' []) [] (2 ^ 0 * (6 * ε) ^ k) 1 ∅ := (Cert.of_dvd (y := 0) (by simp) (by simp) (by simp)).weaken (by rw [norm_zero, zero_div]; positivity)
    refine ⟨[], (·.casesOn ∅ fun _ => 1), (·.casesOn 1 fun _ => ∅), rfl, rfl, by simp, (·.casesOn .one fun _ => .empty), (·.casesOn (zero (c 0)) fun _ => c _), ?_⟩
    rintro (_ | i) k m e p ⟨⟩
    refine mul_emb (subset_span ?_) _
    obtain _ | k := k; exact .inl rfl
    obtain _ | m := m; exacts [by omega, .inr (by simp [fewer, ball])]
  | cons g l ih => ?_
  rw [List.pairwise_cons] at apart; rw [List.forall_mem_cons] at off
  obtain ⟨T, ct, head, tail⟩ := exists_lies_list apart.1
  obtain ⟨A, subA, ca, onA⟩ := head.exists_countable
  obtain ⟨π, p, c, dis, lp, lc, cert⟩ : ∃ (π : 𝔖) (p c : K), Disjoint (S ∪ T ∪ A) (𝒜.sites [(some j, π)]) ∧ Lies (R ∪ T)ᶜ p ∧ Lies (R ∪ T)ᶜ c ∧
      𝒜.Cert {g • t, g • t'} [(some j, π)] (3 * ε) {p} {g • t * emb K F p - g • t' * emb K F c} := by
    obtain ⟨π, p, c, dis, lp, lc, cert⟩ := h.exists_certificate_fresh_sites g ((excess_kerRow_le_norm_sub g a t t').trans near) ((s.union ct).union ca) (r.union ct)
      (lies_pi.2 (Sum.rec (fun _ => Set.compl_union .. ▸ (lies_prod.1 (lies_prod.1 (off.1.inter head)).2).2) fun _ => .of_fixed (x := g • (1 : F)) (by simp)))
    change 𝒜.Cert (.range (Sum.elim (fun _ : Unit => g • t) fun _ : Unit => g • t')) _ _ _ (.range fun _ : Unit => g • t * emb K F p - ∑ _ : Unit, g • t' * emb K F (c () ())) at cert
    exact ⟨π, p, c () (), dis, lp, (lc.apply _).apply _, by simpa [Set.pair_comm] using cert⟩
  simp only [Set.disjoint_union_left] at dis
  obtain ⟨X, subX, cx, onX⟩ := (lies_prod.2 ⟨lp, lc⟩).exists_countable
  obtain ⟨H, ch, hA, hX, hW, hT⟩ : ∃ H : Set Site, H.Countable ∧ A ⊆ H ∧ X ⊆ H ∧ 𝒜.sites [(some j, π)] ⊆ H ∧ T ⊆ Hᶜ :=
    ⟨_, ca.union (cx.union (𝒜.countable [(some j, π)])), by simp, fun _ m => .inr (.inl m), fun _ m => .inr (.inr m), by have := dis.1.2; clear * - this subA subX; tauto_set⟩
  have tailH (g m) := (tail g m).mono hT
  have ld {S} (h : Lies S (g • (t, t', a))) (k : Lies S (p, c)) : Sits S {g • t * emb K F p - g • t' * emb K F c} := .single (lies_sub
    (lies_mul (sits_pair h _ (.inl rfl)) ((OpHom.lies_iff _).2 (lies_prod.1 k).1)) (lies_mul (sits_pair h _ (.inr rfl)) ((OpHom.lies_iff _).2 (lies_prod.1 k).2)))
  obtain ⟨w, D, Z, len, num, far, sits, certs, mem⟩ := ih apart.2 ((s.union ct).union ch) (r.union ch) fun g m => Set.compl_union .. ▸ (off.2 g m).inter (tailH g m)
  simp only [Set.disjoint_union_left] at far
  have sep := far.2.mono_left hW
  have next (k) : 𝒜.Cert (full t t' (g :: l)) ([(some j, π)] ++ w) (2 ^ (l.length + 1) * (6 * ε) ^ (k + 1)) ({p} * D (k + 1) ∪ D k)
      ({g • t, g • t'} * Z (k + 1) ∪ {g • t * emb K F p - g • t' * emb K F c} * Z k) := by
    have out (k) := (sits k).mono (Set.compl_subset_compl.2 Set.subset_union_right)
    have sub {Y : Set F} (m : Y ⊆ span Kᵐᵒᵖ {g • t, g • t'}) (o : Sits H Y) (k) : Y * Z k ⊆ span Kᵐᵒᵖ (full t t' (g :: l)) :=
      Set.mul_subset_iff.2 fun y a z b => View.mul_mem_span (by simp) (m a) ((certs k).subset b) (sits_pair (onA.mono hA)) (o y a) (out k z b)
    refine .weaken (δ := 2 ^ l.length * (6 * ε) ^ (k + 1) + 2 ^ l.length * (6 * ε) ^ k * (6 * ε)) ⟨.cons (fun _ m => sep.mono (𝒜.subset_sites (by simp)) (𝒜.subset_sites m)) (certs 0).apart,
      (cert.finite.mul (certs _).finite).union (certs _).finite, (Set.Finite.mul (by simp) (certs _).finite').union (cert.finite'.mul (certs _).finite'),
      𝒜.sites_append ▸ ((cert.sits.mono Set.subset_union_left).mul ((certs _).sits.mono Set.subset_union_right)).union ((certs _).sits.mono Set.subset_union_right),
      Set.union_subset (sub subset_span (sits_pair (onA.mono hA)) _) (sub cert.subset (ld (onA.mono hA) (onX.mono hX)) _), fun z m => ?_, fun z m => ?_⟩ (le_of_eq (by ring))
    · have mul {Y δ} (h : z.V.Dim z.θ {g • t, g • t'} _ _ δ Y) (f o k) := h.mul ((certs k).dim z m) (by simp) (finite_full l) f (certs k).finite' (𝒜.countable _) (𝒜.countable _)
        (𝒜.on_word m [(some j, π)]) (𝒜.on_word m w) hW far.2.subset_compl_left (sits_pair (onA.mono (Set.subset_sdiff.2 ⟨hA, dis.2⟩)))
        (sits_full fun g m => (tail g m).mono (Set.subset_sdiff.2 ⟨hT, far.1.2⟩)) o (out k)
      rw [sites_append, z.word_append]
      exact ((mul (.one subset_span) (by simp) (sits_pair (onA.mono hA)) _).union (mul (cert.dim z m) (by simp) (ld (onA.mono hA) (onX.mono hX)) _)).weaken (by linarith)
    rw [z.word_append, Set.image_union, Set.image_mul]
    exact ((cert.weaken (δ' := 6 * ε) (by linarith)).onto z m).step ((certs _).onto z m) ((certs _).onto z m) (by simp) ((certs _).finite.image _) ((certs _).finite.image _) (int_image z) (int_image z) (int_image z)
      (𝒜.countable w) ((𝒜.on_word m _).mono sep.subset_compl_right) (𝒜.on_word m w) ((cert.sits.mono sep.subset_compl_right).image _) ((certs _).sits.image _) ((certs _).sits.image _)
  have out (k) := (sits k).mono (Set.compl_subset_compl.2 Set.subset_union_left)
  refine ⟨[(some j, π)] ++ w, (·.casesOn ∅ fun k => {p} * D (k + 1) ∪ D k),
    (·.casesOn (full t t' (g :: l)) fun k => {g • t, g • t'} * Z (k + 1) ∪ {g • t * emb K F p - g • t' * emb K F c} * Z k), by simpa, by simp [num],
    𝒜.sites_append ▸ dis.1.1.union_right far.1.1, (·.casesOn (sits_full (List.forall_mem_cons.2 off)) fun k => ((sits_pair off.1).mul (out _)).union
      ((ld off.1 ((lies_prod.2 ⟨lp, lc⟩).mono (Set.compl_subset_compl.2 Set.subset_union_left))).mul (out _))), (·.casesOn (zero (next 0)) next), ?_⟩
  rintro (_ | i) k m e q hq; exact hq.elim
  obtain _ | k := k; exact mul_emb (subset_span (.inl (prod_mem _))) _
  obtain rfl : m = i + k + 1 := by omega
  rw [fewer_cons, List.map_cons, List.prod_cons]
  obtain ⟨p, rfl, q, hq, rfl⟩ | hq := hq; swap
  · rw [mul_assoc]
    exact mul_span (mem i (k + 1) _ rfl q hq) fun y m => subset_span (m.imp (.inl <| Set.mul_mem_mul (.inl rfl) ·) (.inr <| Set.mul_mem_mul rfl ·))
  have comm {y : F} (h : Lies Hᶜ y) : Commute (emb K F p) y ∧ Commute (emb K F c) y :=
    (lies_prod.1 (onX.mono hX)).imp (Apart.commute ⟨H, (OpHom.lies_iff _).2 ·, h⟩) (Apart.commute ⟨H, (OpHom.lies_iff _).2 ·, h⟩)
  have lt := sits_full tailH _ (prod_mem l)
  have lq := lies_mul lt ((OpHom.lies_iff (emb K F)).2 (((certs _).sits q hq).mono far.2.subset_compl_left))
  rw [map_mul, (comm lt).1.symm.mul_mul_mul_comm]
  conv => enter [2, 1]; rw [← sub_add_cancel (g • t * emb K F p) (g • t' * emb K F c)]
  rw [add_mul, (comm lq).2.right_comm]
  refine add_mem (mul_span (mem _ k (i + k) (by omega) q hq) fun y m => m.elim (subset_span <| .inl <| .inr <| Set.mul_mem_mul rfl ·) fun m => ?_)
    (mul_emb (mul_span (mem _ (k + 1) (i + k + 1) (by omega) q hq) fun y m => subset_span (m.imp (.inl <| Set.mul_mem_mul (.inr rfl) ·) (.inl <| Set.mul_mem_mul rfl ·))) _)
  have := comm (sits_full tailH _ (fewer_subset _ _ m))
  rw [sub_mul, this.1.right_comm, this.2.right_comm]
  exact sub_mem (mul_emb (subset_span (.inr (.inr (Set.mul_mem_mul rfl m)))) _) (mul_emb (subset_span (.inr (.inl (Set.mul_mem_mul rfl (fewer_mono _ _ m))))) _)

theorem Spells.trade {j : J} (h : 𝒜.Spells j (.single a) ε) (near : ‖t - t' * a‖ ≤ ε) (one : 6 * ε ≤ 1) (apart : l.Pairwise fun g h => g • (t, t', a) ⫫ h • (t, t', a))
    (u : U.Finite) (f : C.Finite) {d : F} (far : ∀ g ∈ l, ∀ c ∈ C, g • (t, t', a) ⫫ c) (le : {d} * ball t t' l l.length * C ⊆ span Kᵐᵒᵖ U) (r : ℕ) :
    𝒜.Step U l.length 0 (2 ^ l.length * (6 * ε) ^ (r / 2 + 1)) ({d * (l.map (· • t)).prod} * C) ({d} * ball t t' l r * C) := by
  have := f.to_subtype
  have e0 := (norm_nonneg _).trans near
  obtain ⟨T, ct, off, on⟩ := exists_lies_list fun g m => pi_apart.2 fun c : C => (far g m c c.2).symm
  rw [← Set.singleton_mul_singleton]
  refine step_mul u (finite_full l) f ct (sits_full on) (fun c m => off.apply ⟨c, m⟩) (Set.singleton_subset_iff.2 (prod_mem l)) (fewer_subset l (r + 1))
    (subset_trans (by gcongr; exact full_subset l) le) fun S R s c d => ?_
  obtain ⟨w, D, Z, len, num, dis, sits, cert, mem⟩ := h.powers near apart s c fun g m => (on g m).mono d.subset_compl_left
  have k := (cert (r - r / 2 + 1)).weaken (δ' := 2 ^ l.length * (6 * ε) ^ (r / 2 + 1))
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) one (by omega)) (by positivity))
  exact ⟨w, _, _, { cert (r / 2 + 1) with finite' := k.finite', subset := k.subset, dim := k.dim }, len.le, num.le, dis, sits _,
    fun _ e => (e : _ = _).symm ▸ mem _ _ (r + 1) (by omega)⟩

end Alphabet
end FormsAsCovers.Blur.Thick.Rules
