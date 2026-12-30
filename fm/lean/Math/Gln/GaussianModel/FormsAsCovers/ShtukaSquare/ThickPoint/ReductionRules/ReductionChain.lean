import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.ReductionRules.TensorPowers
import Gln.GaussianModel.AllRanks.Transport.FieldExtension

noncomputable section

namespace FormsAsCovers.Blur.Thick.Rules
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent MulOpposite Matrix
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open GaussianFoundations.Laurent.Converse (mod fg_mod)
open FormsAsCovers.Blur.Contact (red lat)
open Grand.Variety (Consts emb excess ideal)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F E J ι : Type} [OpField K] [OpField F] [Consts K F] [VField E] [Fintype ι] {ε δ ρ ρ' : ℝ} {S : Set Site} {X Y : (lin K).Sub ι} {M : Submodule Kᵐᵒᵖ (ι → K)}

theorem exists_mod (f : M.FG) : ∃ X : (lin K).Sub ι, mod X = M := ⟨⟨_, M, f, rfl⟩, rfl⟩

theorem Rk_mod_mod (X Y : (lin K).Sub ι) : Rk (mod X) (mod Y) = .ofReal (exc X Y) := by
  rw [excess_eq_rank_sub_rank_inf, ENNReal.ofReal_sub _ (rk_nonneg _)]
  refine ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ?_
  rw [← Grand.Transport.Rk_mod, ← Grand.Transport.Rk_mod, ← Rk.self_inf]; exact Rk.add_of_le inf_le_left bot_le

theorem exists_le_sup (h : mod X ≤ M ⊔ mod Y) : ∃ C, mod C ≤ M ∧ X ≤ C ⊔ Y := by
  obtain ⟨s, e⟩ := fg_mod X
  choose a ma b mb eq using fun x : s => Submodule.mem_sup.1 (h (e.le (subset_span x.2)))
  obtain ⟨C, k⟩ := exists_mod (Submodule.fg_span (R := Kᵐᵒᵖ) (Set.finite_range a))
  exact ⟨C, k ▸ span_le.2 (Set.range_subset_iff.2 ma), show mod X ≤ mod (C ⊔ Y) from e ▸ span_le.2 fun x m => Lin.Sub.mem_sup.2 ⟨_, k.ge (subset_span ⟨⟨x, m⟩, rfl⟩), _, mb _, eq _⟩⟩

theorem exists_rk_le (h : Rk (mod X) M < .ofReal ρ) : ∃ Y : (lin K).Sub ι, rk Y ≤ ρ ∧ mod X ≤ M ⊔ mod Y := by
  obtain ⟨Z, l, g, near⟩ := Rk.exists_fg_near (X := mod X ⊓ M) (Y := ⊥) (ne_top_of_le_ne_top (Rk_ne_top (fg_mod X) ⊥) (Rk.mono_left inf_le_left)) (tsub_pos_of_lt h).ne'
  obtain ⟨p, proj⟩ := Converse.exists_proj g
  obtain ⟨Y, e⟩ := exists_mod ((fg_mod X).map (1 - p))
  refine ⟨Y, (ENNReal.ofReal_le_ofReal_iff (ENNReal.ofReal_pos.1 (pos_of_gt h)).le).1 ?_, fun x m => Submodule.mem_sup.2 ⟨_, (l (proj.map_mem x)).2, _, e.ge ⟨x, m, rfl⟩, by simp⟩⟩
  rw [← Grand.Transport.Rk_mod, e, Rk.map_bot]
  exact (Rk.triangle ..).trans ((add_le_add (Rk.self_inf ..).le ((Rk.anti_right (sup_le (fun x m => by simp [proj.map_id x m]) bot_le)).trans near.le)).trans (add_tsub_cancel_of_le h.le).le)

theorem exists_generator (c : S.Countable) {D : Set K} (f : D.Finite) (s : Sits Sᶜ D) : ∃ e ∈ span Kᵐᵒᵖ D, Lies Sᶜ e ∧ e * e = e ∧ ∀ d ∈ D, ran d ≤ ran e := by
  induction D, f using Set.Finite.induction_on with
  | empty => exact ⟨0, zero_mem _, .of_fixed smul_zero, by simp⟩
  | @insert d D _ _ ih =>
    obtain ⟨p, m, l, -, h⟩ := ih fun x m => s x (.inr m)
    obtain ⟨e, (eq : ran e = _), k⟩ := Converse.exists_line (ran d ⊔ ran p)
    obtain ⟨g, fix, l⟩ := Lies.exists_copy ((On Sᶜ).sup (on_ran (s d (.inl rfl))) (on_ran l)) c (Nominal.lies e)
    have i : e * e = e := (k _).1 (ran_le.1 eq.le)
    replace eq : ran (g • e) = ran d ⊔ ran p := by rw [← smul_ran, eq, fix]
    obtain ⟨x, y, sum⟩ := ran_le_sup.1 eq.le
    exact ⟨g • e, sum ▸ add_mem (Submodule.smul_mem _ (op x) (subset_span (.inl rfl))) (Submodule.smul_mem _ (op y) (Submodule.span_mono (Set.subset_insert ..) m)), l,
      by rw [← smul_mul', i], eq ▸ Set.forall_mem_insert.2 ⟨le_sup_left, fun x m => (h x m).trans le_sup_right⟩⟩

theorem dot_mem {κ : K →ₒ E} (int : ∀ c, 0 ≤ v (κ c)) {r : ι → E} {M : Submodule (𝒪 E)ᵐᵒᵖ E} (h : ∀ ξ : ι → K, ξ ∈ X → r ⬝ᵥ (κ <| ξ ·) ∈ M) (x) (m : x ∈ lat (linEmb κ X)) :
    r ⬝ᵥ (x ·) ∈ M := by
  obtain ⟨e, a, b⟩ := Contact.exists_projection X
  rw [← (Contact.isProj_linEmb κ (fun _ _ => int _) a b).fix (Contact.mem_lat.1 m), dotProduct_mulVec]
  exact M.sum_mem fun j _ => M.smul_mem (op (x j)) (h _ (a j))

variable (K) in
def comb (n : ι → F) : (ι → K) →ₗ[Kᵐᵒᵖ] F :=
  ⟨⟨fun ξ => n ⬝ᵥ (emb K F <| ξ ·), by simp [dotProduct, mul_add, Finset.sum_add_distrib]⟩, by simp [dotProduct, Finset.sum_mul, mul_assoc]⟩

variable {𝒜 : Alphabet K F J} {a : J → F} {e : Equation F} {n : ι → F} {N : Set F} {q k k' : ℕ}

theorem chernoff_le {l r : ℕ} (z : 0 ≤ ε) (small : ε ≤ 4⁻¹ ^ (q + 1)) (h : l ≤ q * r) : 2 ^ l * ε ^ (r / 2 + 1) ≤ 2⁻¹ ^ r / 2 := calc
  _ ≤ 2 ^ l * (2⁻¹ : ℝ) ^ (2 * (q + 1) * (r / 2 + 1)) := by rw [pow_mul, pow_mul]; gcongr; exact small.trans_eq (by norm_num)
  _ ≤ 2 ^ l * 2⁻¹ ^ (l + r + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by simp) (by norm_num) (by nlinarith [show r + 1 ≤ 2 * (r / 2 + 1) by omega])) (by simp)
  _ = _ := by simp [pow_add, field]

variable (trade : ∀ j, 𝒜.Spells (some j) (.single (a j)) (6 * ε)) (eqn : 𝒜.Spells none e (6 * ε)) (z : 0 ≤ ε) (small : 144 * ε ≤ 4⁻¹ ^ (q + 1))
include trade eqn z small

theorem finite_and_subset_span_and_exists_step (h : NearlyBoundedDimension K a q ε e (.range n) k k' δ ρ N) : N.Finite ∧ N ⊆ span Kᵐᵒᵖ (.range n) ∧
    ∀ ρ' > ρ, ∃ G : (lin K).Sub ι, rk G ≤ ρ' ∧ 𝒜.Step (.range n) k k' (δ / 2) N ((mod G).map (comb K n)) := by
  have u := Set.finite_range n
  induction h with
  | empty => exact ⟨by simp, by simp, fun _ l => ⟨⊥, by simpa using l.le, (Alphabet.step_of_dvd (y := 0) (by simp) (by simp)).mono le_rfl le_rfl (by simp)⟩⟩
  | mono _ a b c d ih => exact ⟨ih.1, ih.2.1, fun r l => (ih.2.2 r (d.trans_lt l)).imp fun _ => .imp_right (.mono a b (by linarith))⟩
  | @close _ _ δ ρ δ' ρ' N N' _ f sub close ih =>
    refine ⟨f, sub, fun r l => ?_⟩
    obtain ⟨s, l₁, l₂⟩ := exists_between (lt_sub_iff_add_lt'.2 l)
    obtain ⟨G, g, step⟩ := ih.2.2 (r - s) (by linarith)
    obtain ⟨p, y, ny, le⟩ := close
    choose! ξ eq using fun x m => mem_span_range.1 (@sub x m)
    obtain ⟨X, hX⟩ := exists_mod (Submodule.fg_span (R := Kᵐᵒᵖ) (f.image ξ))
    obtain ⟨Y, ry, cover⟩ := exists_rk_le (X := X) (M := (span Kᵐᵒᵖ N' ⊔ ideal K y).comap (comb K n)) (ρ := s) <| by
      rw [← Rk.map_left, hX, Submodule.map_span, Set.image_image, Set.EqOn.image_eq_self (f := fun x => comb K n (ξ x)) eq]
      exact le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 l₁)
    have mono {A} (l : A ≤ G ⊔ Y) : ((mod A).map (comb K n) : Set F) ⊆ span Kᵐᵒᵖ ((mod (G ⊔ Y)).map (comb K n) : Set F) := fun _ ⟨x, m, e⟩ => subset_span ⟨x, l m, e⟩
    suffices one : 𝒜.Step (.range n) 0 0 (‖y‖ / 2) N (N' ∪ (mod Y).map (comb K n)) by
      replace one := (one.trans u f (step.union _)).span (Set.union_subset (mono (A := G) le_sup_left) (mono (A := Y) le_sup_right))
      exact ⟨G ⊔ Y, by linarith only [rk_sup_add_inf G Y, rk_nonneg (G ⊓ Y), g, ry], one.mono le_rfl le_rfl (by linarith only [ny])⟩
    refine Alphabet.step_of_dvd f fun x m => ?_
    obtain ⟨b, mb, c, mc, sum⟩ := Submodule.mem_sup.1 (cover (hX.ge (subset_span ⟨x, m, rfl⟩)))
    obtain ⟨d, md, w, mw, sum'⟩ := Submodule.mem_sup.1 mb
    have : x - w = d + comb K n c := by rw [← show comb K n (ξ x) = x from eq x m, ← sum, map_add, ← sum']; abel
    exact ⟨w, sub_sub_cancel x w ▸ sub_mem (sub m) (this ▸ add_mem (span_le.2 ih.2.1 md) (mem_span_range.2 ⟨c, rfl⟩)), mw,
      by rw [this, Submodule.span_union]; exact Submodule.add_mem_sup md (subset_span ⟨c, mc, rfl⟩)⟩
  | trade j t t' d l r C _ near len f apart far le ih =>
    have fin := ((Set.finite_singleton (d * (l.map (· • t)).prod)).mul f).union (ih.1.subset Set.subset_union_right)
    refine ⟨fin, Set.union_subset (subset_trans (Set.mul_subset_mul_right (s₂ := {d} * ball t t' l l.length) (Set.singleton_subset_iff.2 (Set.mul_mem_mul rfl (Alphabet.full_subset l (Alphabet.prod_mem l))))) le)
      (Set.subset_union_right.trans ih.2.1), fun s k => (ih.2.2 s k).imp fun _ => .imp_right fun h => ?_⟩
    exact ((((trade j).trade (by linarith) (by linarith [pow_le_one₀ (a := (4⁻¹ : ℝ)) (n := q + 1) (by simp) (by norm_num)]) apart u f far le r).union _).trans u fin h).mono
      le_rfl le_rfl (by linarith [chernoff_le (ε := 6 * (6 * ε)) (by positivity) (by linarith) len])
  | equation g d C _ f far le ih =>
    have fin := (((Set.finite_singleton d).mul (Set.finite_range (g • e.a))).mul f).union (ih.1.subset Set.subset_union_right)
    refine ⟨fin, Set.union_subset le (Set.subset_union_right.trans ih.2.1), fun s k => (ih.2.2 s k).imp fun _ => .imp_right fun h => ?_⟩
    exact (((eqn.step (by positivity) u f far le (Set.subset_union_left.trans ih.2.1)).union _).trans u fin h).mono le_rfl le_rfl
      (by linarith [pow_le_of_le_one (a := (4⁻¹ : ℝ)) (n := q + 1) (by simp) (by norm_num) q.succ_ne_zero])

theorem exists_rule (h : NearlyBoundedDimension K a q ε e (.range n) k k' δ ρ N) (lt : ρ < ρ') : ∃ (S : Set Site) (w : _) (p : K) (C X G : (lin K).Sub ι),
    (S.Countable ∧ Lies S n ∧ Lies S X ∧ Lies S G ∧ Lies Sᶜ p) ∧ w.length ≤ k + k' ∧ w.countP (·.1.isNone) ≤ k' ∧ (S :: w.map fun l => l.2 '' 𝒜.Λ l.1).Pairwise Disjoint ∧
    rk G ≤ ρ' ∧ X ⊓ (ran p).pow ι ≤ C ⊔ G ∧ (∀ Y, ∀ Λ > 0, excess K Λ N ∅ ≤ exc X Y / Λ + exc (linEmb (emb K F) Y) (kerRow n)) ∧ ∀ z ∈ 𝒜.pairs,
      exc (red z.θ (linEmb z.V.κ C)) (red z.θ (z.V.y (kerRow n) ⊔ (z.word w).pow ι)) + exc ⊤ (red z.θ (ran (z.V.κ p)) ⊔ red z.θ (z.word w)) ≤ 3 / 2 * δ * exc ⊤ (z.word w) := by
  obtain ⟨f, sub, h⟩ := finite_and_subset_span_and_exists_step trade eqn z small h
  obtain ⟨G, rG, T, -, step⟩ := h ρ' lt
  have := f.to_subtype
  choose ξ eq using fun x : N => mem_span_range.1 (sub x.2)
  obtain ⟨X, hX⟩ := exists_mod (Submodule.fg_span (R := Kᵐᵒᵖ) (Set.finite_range ξ))
  obtain ⟨S, s, on⟩ := exists_lies (n, X, G, ξ)
  simp only [lies_prod] at on
  obtain ⟨w, D, Z, cert, len, num, dis, -, mem⟩ := step S ∅ s (by simp) (by simp)
  obtain ⟨p, mp, lp, idem, gen⟩ := exists_generator s cert.finite (cert.sits.mono dis.subset_compl_left)
  obtain ⟨C, small, cover⟩ := exists_le_sup (X := X ⊓ (ran p).pow ι) (Y := G) (M := (span Kᵐᵒᵖ Z).comap (comb K n)) fun x ⟨m, k⟩ => by
    rw [← show p • x = x from funext fun i => (ran_le_idem idem).1 (ran_le.2 (Lin.Sub.mem_pow.1 k i))]
    refine (span_le (p := Submodule.comap (DistribSMul.toLinearMap Kᵐᵒᵖ (ι → K) p) ((span Kᵐᵒᵖ Z).comap (comb K n) ⊔ mod G))).2 (Set.range_subset_iff.2 fun y => ?_) (hX.le m)
    have k : comb K n (op p • ξ y) ∈ span Kᵐᵒᵖ (Z ∪ (mod G).map (comb K n)) :=
      (span_le (p := Submodule.comap (comb K n ∘ₗ Converse.along (ξ y)) (span Kᵐᵒᵖ (Z ∪ (mod G).map (comb K n))))).2 (fun d m => Submodule.mem_comap.2 <| Set.mem_of_eq_of_mem (((comb K n).map_smul (op d) _).trans (congrArg (· * _) (eq y))) (mem y y.2 d m)) mp
    rw [Submodule.span_union, Submodule.span_eq, show op p • ξ y = p • ξ y from funext fun i => Apart.commute ⟨S, (on.2.2.2.apply y).apply i, lp⟩] at k
    obtain ⟨b, mb, _, ⟨c, mc, rfl⟩, sum⟩ := Submodule.mem_sup.1 k
    exact Submodule.mem_sup.2 ⟨p • ξ y - c, by rwa [Submodule.mem_comap, map_sub, ← sum, add_sub_cancel_right], c, mc, sub_add_cancel ..⟩
  refine ⟨S, w, p, C, X, G, ⟨s, on.1, on.2.1, on.2.2.1, lp⟩, len, num, .cons (List.forall_mem_map.2 fun _ m => dis.mono_right (𝒜.subset_sites m)) (List.pairwise_map.2 cert.apart),
    rG, cover, fun Y Λ pos => ?_, fun z m => ?_⟩
  · obtain ⟨y, -, dvd, -, ny⟩ := exists_pivot (linEmb (emb K F) Y) n
    refine ny ▸ Variety.excess_le (div_nonneg (exc_nonneg ..) pos.le) ?_
    rw [mul_div_cancel₀ _ pos.ne', ← Rk_mod_mod]
    refine le_trans (Rk.mono (X' := (mod X).map (comb K n)) (span_le.2 fun x m => Submodule.mem_map.2 ⟨_, hX.ge (subset_span ⟨⟨x, m⟩, rfl⟩), eq _⟩) (le_sup_of_le_right ?_)) (Rk.map_le (comb K n) (mod X) (mod Y))
    rintro _ ⟨x, m, rfl⟩
    exact ⟨_, (dvd _ (Converse.line_le.1 ((Contact.linEmb_line ..).ge.trans ((linEmb _).toLax.mono (Converse.line_le.2 m))))).symm⟩
  have off := on.1.mono dis.subset_compl_right
  obtain ⟨r, u, prim, lr, lu⟩ := exists_primitive ((z.V.excess_top_kerRow_le (n := n) fun _ => one_dvd _).trans (rank_le_one _)) (𝒜.countable w) (z.V.y.on (on_kerRow off))
  obtain ⟨τ, fit, val⟩ := View.exists_values prim.ker.ge prim.left
  obtain ⟨y, ny, low⟩ := (cert.dim z m).faint fit (Set.forall_mem_image.2 (Set.forall_mem_range.2 fun i => val i ▸ lr.apply i))
  have one := prim.excess_reduction_le_norm ⟨_, 𝒜.on_word m w, lu⟩ <| dot_mem (X := C) (M := Rules.low z.θ _ y) z.V.int fun ξ k => by
    have := cert.finite'.fintype
    obtain ⟨c, (e : _ = n ⬝ᵥ _)⟩ := (mem_span_range (K := K) (n := (Subtype.val : Z → F)) (z := comb K n ξ)).1 (by simpa using small k)
    rw [← funext val, ← fit.map_dot fun i => subset_span ⟨i, rfl⟩, ← e, fit.map_dot fun x : Z => cert.subset x.2]
    exact sum_mem fun x _ => Submodule.smul_mem _ (op (𝒪.mk _ (z.V.int (c x)))) (low ⟨x, x.2, rfl⟩)
  have two := Onto.excess_top_le_of_onto (z.V.int p) <| (cert.onto z m).mono le_rfl <| Set.image_subset_iff.2 fun d k => by
    obtain ⟨c, rfl⟩ := ran_le_ran.1 (gen d k)
    exact Submodule.mem_span_singleton.2 ⟨op (𝒪.mk _ (z.V.int c)), (map_mul ..).symm⟩
  linarith

end FormsAsCovers.Blur.Thick.Rules
