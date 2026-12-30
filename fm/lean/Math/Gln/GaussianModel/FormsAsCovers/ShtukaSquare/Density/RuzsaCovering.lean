import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.NearlyVanishing

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety MulOpposite
open Set hiding mul_union
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F F' : Type} [OpField K] [OpField F] [OpField F'] [Consts K F] [Consts K F'] {A B O Z : Set F} {S S' : Set Site} {r η γ Λ V : ℝ} {y : F}

theorem lies_val (c : A.Countable) : Lies S (Subtype.val : A → F) ↔ ∀ a ∈ A, Lies S a := have := c.to_subtype; lies_pi.trans Subtype.forall

theorem exists_halves (a : A.Countable) (b : B.Countable) (π : 𝔖) (h : ∀ x ∈ A, Lies Sᶜ (π • x)) (k : ∀ x ∈ B, Lies S x) :
    ∃ g : 𝔖, (∀ x ∈ A, g • π • x = ev x) ∧ ∀ x ∈ B, g • x = od x := by
  obtain ⟨u, e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even a
  obtain ⟨w, f⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd b
  have := a.to_subtype; have := b.to_subtype
  obtain ⟨g, p, q⟩ := Apart.exists_glue (x := π • (Subtype.val : A → F)) (y := (Subtype.val : B → F)) (g := u * π⁻¹) (h := w)
    (.symm ⟨S, (lies_val b).2 k, lies_pi.2 fun x => h x x.2⟩) <| Lies.apart (S := GaussianFoundations.TestsBoundedBy.even '' univ) (T := GaussianFoundations.TestsBoundedBy.odd '' univ)
      (lies_pi.2 fun x => by rw [mul_smul, inv_smul_smul, Pi.smul_apply, ← e x x.2]; exact lies_move _ (Nominal.lies _))
      (lies_pi.2 fun x => by rw [Pi.smul_apply, ← f x x.2]; exact lies_move _ (Nominal.lies _)) (by simp [disjoint_left, GaussianFoundations.TestsBoundedBy.even, GaussianFoundations.TestsBoundedBy.odd])
  exact ⟨g, fun x m => (congrFun p ⟨x, m⟩).trans (by rw [mul_smul, inv_smul_smul]; exact (e x m).symm), fun x m => (congrFun q ⟨x, m⟩).trans (f x m).symm⟩

theorem excess_copy_mul (a : A.Countable) (b : B.Countable) (π : 𝔖) (h : ∀ x ∈ A, Lies Sᶜ (π • x)) (k : ∀ x ∈ B, Lies S x) :
    excess K Λ ((π • ·) '' A * B) ∅ = excess K Λ (tens A B) ∅ := by
  obtain ⟨g, p, q⟩ := exists_halves a b π h k
  rw [← excess_copy g, image_empty, tens, ← image_congr p, ← image_congr q, ← image_image (g • ·) (π • ·)]
  exact congrArg (excess K Λ · ∅) (image_mul (MulDistribMulAction.toMonoidHom F g))

theorem excess_mul (a : A.Countable) (b : B.Countable) (h : ∀ x ∈ A, Lies Sᶜ x) (k : ∀ x ∈ B, Lies S x) : excess K Λ (A * B) ∅ = excess K Λ (tens A B) ∅ := by
  simpa using excess_copy_mul (K := K) (Λ := Λ) a b 1 (by simpa using h) k

theorem excess_copy_tens (a : A.Countable) (b : B.Countable) (π : 𝔖) : excess K Λ (tens ((π • ·) '' A) B) ∅ = excess K Λ (tens A B) ∅ := by
  obtain ⟨S, c, k⟩ := exists_lies_all b
  have := a.to_subtype
  obtain ⟨g, h⟩ := exists_copy_off (π • (Subtype.val : A → F)) c
  rw [← excess_copy_mul (a.image (π • ·)) b g (forall_mem_image.2 fun x m => h.apply ⟨x, m⟩) k,
    ← excess_copy_mul a b (g * π) (fun x m => mul_smul g π x ▸ h.apply ⟨x, m⟩) k]
  simp only [image_image, mul_smul]

theorem excess_tens_card {k : ℕ} (c : A.encard ≤ k) (z : 0 ≤ Λ) : excess K (Λ * k) (tens A B) ∅ ≤ excess K Λ B ∅ := le_excess fun y r p h => by
  have : Rk (span Kᵐᵒᵖ A) (ideal K 0) ≤ .ofReal (k * 1) := by
    lift A to Finset F using finite_of_encard_le_coe c
    refine (Rk.mono_left (X' := ⨆ a : A, Kᵐᵒᵖ ∙ a.1) (span_le.2 fun a m => Submodule.mem_iSup_of_mem ⟨a, m⟩ (subset_span rfl))).trans ?_
    exact (Rk.iSup_le_sum ..).trans ((Finset.sum_le_sum fun _ _ => Rk_span_le ..).trans (by simpa using c))
  have := excess_tens_le_of p zero_le_one k.cast_nonneg h this
  rw [excess_comm] at this; simpa using this

variable [Serves K F]

theorem exists_sample_le (a : A.Finite) {X : Submodule Kᵐᵒᵖ F} (l : X ≤ span Kᵐᵒᵖ A) (h : Rk (span Kᵐᵒᵖ A) X ≤ .ofReal r) (z : 0 ≤ r) (p : 0 < η) :
    ∃ σ ∈ X, Rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ ∅ ⊔ ideal K σ) ≤ .ofReal (r + η) := by
  obtain ⟨_, le, ⟨S, rfl⟩, e⟩ := Rk.exists_fg_near (X := X) (Y := ⊥) (ne_top_of_le_ne_top (Rk_ne_top (Submodule.fg_span a) ⊥) (Rk.mono_left l)) (ENNReal.ofReal_pos.2 p).ne'
  obtain ⟨σ, mem, dvd⟩ := exists_sample K S.finite_toSet
  exact ⟨σ, le mem, (Rk.triangle _ X _).trans ((add_le_add h ((Rk.anti_right (sup_le (le_sup_of_le_right ((span_le (p := ideal K σ)).2 dvd)) bot_le)).trans e.le)).trans
    (ENNReal.ofReal_add z p.le).ge)⟩

theorem le_excess_image (φ : F →ₒ F') (h : ∀ a, φ (emb K F a) = emb K F' a) (a : A.Finite) (p : 0 < Λ) : excess K Λ A ∅ ≤ excess K Λ (φ '' A) ∅ :=
  le_excess fun y r z l => le_of_forall_pos_le_add fun η q => by
    let f : F →ₗ[Kᵐᵒᵖ] F' := ⟨⟨φ, map_add φ⟩, by simp [h]⟩
    obtain ⟨σ, ⟨-, x, e⟩, k⟩ := exists_sample_le (X := span Kᵐᵒᵖ A ⊓ (ideal K y).comap f) a inf_le_left
      (by rw [Rk.self_inf, ← Rk.map_left, Submodule.map_span]; rwa [Submodule.span_empty, bot_sup_eq] at l) (mul_nonneg p.le z) (mul_pos p q)
    rw [← mul_add] at k
    linarith [excess_le (add_nonneg z q.le) k, (OpHom.rank_map φ σ).ge.trans ((congrArg _ e).trans_le (rank_mul_le_left y x))]

theorem lies_sites (c : S.Countable) : Lies S (Subtype.val : S → Site) := ⟨S, le_rfl, c, fun _ h => funext fun s => h s s.2⟩

variable (K) in
def HasRuzsaCover (S : Set Site) (A O Z : Set F) (k : ℕ) (r ε : ℝ) : Prop := ∃ T : Set F, T.encard ≤ k ∧ (∀ f ∈ T, f ∈ span Kᵐᵒᵖ O ∧ Lies Sᶜ f) ∧
  ∀ S' : Set Site, S'.Countable → ∃ σ ∈ span Kᵐᵒᵖ A, Lies (S' ∩ Sᶜ)ᶜ σ ∧ Rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ ∅ ⊔ ideal K σ) ≤ .ofReal (r + r) ∧
    ∃ w, ‖w‖ ≤ ε ∧ ∀ o ∈ O, σ * o ∈ span Kᵐᵒᵖ (T * A ∪ Z) ⊔ ideal K w

variable (a : A.Finite) (o : O.Finite) (c : S.Countable) (on : ∀ x ∈ A, Lies S x) (off : ∀ x ∈ O, Lies Sᶜ x)
include a o c on off

theorem hasSpectator_one (z : Z.Finite) (r0 : 0 < r) (p : 0 < η)
    (h : ∀ f ∈ span Kᵐᵒᵖ O, Lies Sᶜ f → Rk ((span Kᵐᵒᵖ A).map (lmul K f)) (span Kᵐᵒᵖ Z ⊔ ideal K y) ≤ .ofReal r) : HasRuzsaCover K S A O Z 1 r (‖y‖ + η) := by
  set Y := span Kᵐᵒᵖ Z ⊔ ideal K y
  let P := {f : F | f ∈ span Kᵐᵒᵖ O ∧ Lies Sᶜ f}
  have mul {f t} (m : f ∈ P) (l : Lies Sᶜ t) : f * emb K F t ∈ P := ⟨Submodule.smul_mem _ (op t) m.1, lies_mul m.2 (by simpa)⟩
  have := o.fintype
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt p (Fintype.card O * 2)
  obtain ⟨f, i, max⟩ : ∃ f ∈ P, ∀ g ∈ P, Rk ((span Kᵐᵒᵖ A).map (lmul K g)) Y < Rk ((span Kᵐᵒᵖ A).map (lmul K f)) Y + .ofReal δ := by
    have k := ENNReal.lt_add_right (ne_top_of_le_ne_top (by simp) (iSup₂_le fun f (m : f ∈ P) => h f m.1 m.2)) (ENNReal.ofReal_pos.2 d).ne'
    rw [ENNReal.biSup_add (s := P) ⟨0, zero_mem _, .of_fixed smul_zero⟩, lt_biSup_iff] at k
    exact k.imp fun f ⟨i, k⟩ => ⟨i, fun g j => lt_of_le_of_lt (le_iSup₂_of_le g j le_rfl) k⟩
  obtain ⟨σ, ⟨mem, ker⟩, large⟩ := exists_sample_le (X := span Kᵐᵒᵖ A ⊓ Y.comap (lmul K f)) a inf_le_left (by rw [Rk.self_inf, ← Rk.map_left]; exact h f i.1 i.2) r0.le r0
  refine ⟨{f}, by simp, by rintro _ rfl; exact i, fun S' c' => ?_⟩
  obtain ⟨S₁, sub, c₁, s⟩ := exists_stays (fun _ : Unit => (o.union z).insert y) c'
  replace s := s ()
  have key g (j : g ∈ P) : Rk (Kᵐᵒᵖ ∙ (g * σ)) ((span Kᵐᵒᵖ A).map (lmul K f) ⊔ Y) < .ofReal (2 * δ) := by
    obtain ⟨t, l, e⟩ := flanders_rank_inequality (Y := Y) (c.union c₁) (fun x m => (on x m).mono subset_union_left) (fun t l x m => by
      obtain ⟨b, m, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
      rw [mul_add]
      exact Submodule.add_mem_sup (const_mul_mem l (fun x m => (s x (.inr (.inr m))).mono subset_union_right) ‹_›)
        ⟨_, (commute_off l ((s y (.inl rfl)).mono subset_union_right)).left_comm z⟩) f g mem ker
    have m := mul j (l.mono (compl_subset_compl.2 subset_union_left))
    have := e.trans_lt <| ENNReal.mul_lt_mul_right (by simp) (by simp) <| max (f + g * emb K F t)
      ⟨add_mem i.1 m.1, (lies_prod.2 ⟨i.2, m.2⟩).of fun g k => by rw [smul_add]; exact congr($k.1 + $k.2)⟩
    rw [mul_add] at this
    simpa [ENNReal.ofReal_mul] using lt_of_add_lt_add_left this
  obtain ⟨g, fix, away⟩ := ((lies_sites c).mono (T := (S₁ ∩ Sᶜ)ᶜ) (by tauto_set)).exists_copy (c₁.mono inter_subset_left) (Nominal.lies σ)
  obtain ⟨_, ⟨t, rfl⟩, l, swap⟩ := Serves.out (K := K) g S (fun _ => σ) c fun s m => congrFun fix ⟨s, m⟩
  replace swap : g • σ = emb K F t * σ * emb K F t⁻¹.1 := by rw [show emb K F t * σ = g • σ * emb K F t from swap 0, mul_assoc, ← map_mul]; simp
  choose x nx hx using fun q : O => exists_of_Rk_lt (key _ (mul ⟨subset_span q.2, off q q.2⟩ l))
  obtain ⟨w₁, dvd, n₁⟩ := exists_dvd_all .univ fun q : O => op (x q) • (q * emb K F t * σ)
  obtain ⟨w, ly, lw, nw⟩ := exists_ideal_sup K y w₁
  refine ⟨g • σ, swap ▸ Submodule.smul_mem _ (op _) (const_mul_mem l on mem), away.mono (by gcongr), le_trans ?_ large, w, ?_, fun q m => ?_⟩
  · have := Rk_image_le (MulSemiringAction.toRingHom 𝔖 K g) (DistribSMul.toAddMonoidHom F g) (by simp) A (Y := ideal K σ) (Y' := ideal K (g • σ))
      fun _ => map_dvd (MulSemiringAction.toRingHom 𝔖 F g)
    rw [show DistribSMul.toAddMonoidHom F g '' A = A from (image_congr fun x m => (on x m).fixed fun s m => congrFun fix ⟨s, m⟩).trans (image_id A)] at this
    simpa using this
  · have := n₁.trans (Finset.sum_le_card_nsmul _ _ (2 * δ) fun q _ => (rank_mul_le_right ..).trans (by simpa using (nx q).le))
    rw [Finset.card_univ, nsmul_eq_mul] at this; linarith
  rw [← (Apart.commute ⟨_, (s q (.inr (.inl m))).inter (off q m), away⟩).eq, swap, ← mul_assoc, ← mul_assoc]
  refine Submodule.smul_mem _ (op _) ?_
  have le : (span Kᵐᵒᵖ A).map (lmul K f) ⊔ Y ≤ span Kᵐᵒᵖ ({f} * A ∪ Z) ⊔ ideal K w := by
    rw [Submodule.span_union, sup_assoc, singleton_mul, Submodule.map_span]; exact sup_le_sup_left (sup_le_sup_left ly _) _
  simpa using add_mem (le (hx ⟨q, m⟩)) (Submodule.mem_sup_right (lw (dvd ⟨q, m⟩ (by simp))))

theorem hasSpectator (r0 : 0 < r) (p : 0 < η) (k : ℕ) (z : Z.Finite) (h : Rk (span Kᵐᵒᵖ (O * A)) (span Kᵐᵒᵖ Z ⊔ ideal K y) < k * .ofReal r) :
    HasRuzsaCover K S A O Z k r (‖y‖ + η) := by
  induction k generalizing Z with
  | zero => simp at h
  | succ k ih =>
    by_cases! small : ∀ f ∈ span Kᵐᵒᵖ O, Lies Sᶜ f → Rk ((span Kᵐᵒᵖ A).map (lmul K f)) (span Kᵐᵒᵖ Z ⊔ ideal K y) ≤ .ofReal r
    · exact (hasSpectator_one a o c on off z r0 p small).imp fun T m => ⟨m.1.trans (by simp), m.2⟩
    obtain ⟨f, m, l, big⟩ := small
    have le : (span Kᵐᵒᵖ A).map (lmul K f) ≤ span Kᵐᵒᵖ (O * A) := (Submodule.map_span_le ..).2 fun x n => by
      obtain ⟨g, e, e'⟩ := exists_halves (o.insert f).countable a.countable 1 (by simpa only [one_smul] using forall_mem_insert.2 (And.intro l off)) on
      simp only [one_smul, ← eq_inv_smul_iff (g := g)] at e e'
      have := copy_mem_span g⁻¹ (tens_subset_span (singleton_subset_iff.2 m) (subset_span (s := A)) (mul_mem_tens rfl n))
      rw [smul_mul', ← e f (.inl rfl), ← e' x n] at this
      refine Submodule.span_mono (t := O * A) ?_ this
      exact image_subset_iff.2 (tens_subset.2 fun s i t j => ⟨s, i, t, j, (congrArg₂ _ (e s (.inr i)) (e' t j)).trans (smul_mul' ..).symm⟩)
    rw [← sup_eq_right.2 le, Rk.sup_left, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)] at h
    obtain ⟨T, card, mem, cover⟩ := ih (Z := {f} * A ∪ Z) (((finite_singleton f).mul a).union z) <| by
      have := lt_of_add_lt_add_left ((add_le_add big.le le_rfl).trans_lt h)
      rw [Submodule.map_span] at this; rwa [Submodule.span_union, sup_assoc, singleton_mul]
    exact ⟨T ∪ {f}, (encard_union_le ..).trans (add_le_add card (encard_singleton f).le), fun x n => n.elim (mem x) (by rintro rfl; exact ⟨m, l⟩),
      by rwa [union_mul, union_assoc]⟩

theorem exists_spectator (c' : S'.Countable) (sub : S ⊆ S'ᶜ) (off' : ∀ x ∈ O, Lies S'ᶜ x) (p : 0 < Λ) (q : 0 < V) (many : 1 - γ ≤ excess K Λ A ∅) (few : excess K V (tens A O) ∅ < γ) :
    ∃ T ⊆ (span Kᵐᵒᵖ O : Set F), ∃ σ ∈ span Kᵐᵒᵖ A, ∃ w, T.encard ≤ ⌈V / Λ⌉₊ ∧ 1 - 3 * γ ≤ ‖σ‖ ∧ ‖w‖ ≤ 2 * γ ∧ (∀ f ∈ T, Lies (S ∪ S')ᶜ f) ∧ Lies S'ᶜ σ ∧ Lies S'ᶜ w ∧
      ∀ x ∈ O, σ * x ∈ span Kᵐᵒᵖ (T * A) ⊔ ideal K w := by
  have z : 0 < γ := excess_nonneg.trans_lt few
  rw [← empty_tens (T := ∅), excess_comm, empty_tens, ← excess_mul o.countable a.countable off on] at few
  obtain ⟨y, r, r0, h, lt⟩ := exists_of_excess_lt few
  obtain ⟨T, card, mem, cover⟩ := hasSpectator (K := K) (y := y) a o c on off (mul_pos p z) z ⌈V / Λ⌉₊ finite_empty <| h.trans_lt <| by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), ← mul_assoc]
    exact mul_lt_mul' ((div_le_iff₀ p).1 (Nat.le_ceil _)) (by linarith [norm_nonneg y]) r0 (by positivity)
  obtain ⟨σ, i, -, large, w, nw, cover⟩ := cover ∅ countable_empty
  have := (finite_of_encard_le_coe card).to_subtype
  obtain ⟨g, fix, away⟩ := (lies_prod.2 ⟨(lies_sites c).mono sub, (lies_val o.countable).2 off'⟩).exists_copy c' (Nominal.lies (σ, w, (Subtype.val : T → F)))
  have fS s (m : s ∈ S) : g s = s := congr($fix.1 ⟨s, m⟩)
  have fO x (m : x ∈ O) : g • x = x := congr($fix.2 ⟨x, m⟩)
  have eO : (g • ·) '' O = O := (image_congr fO).trans (image_id O)
  have eA : (g • ·) '' A = A := (image_congr fun x m => (on x m).fixed fS).trans (image_id A)
  simp only [Prod.smul_mk, lies_prod] at away
  refine ⟨(g • ·) '' T, image_subset_iff.2 fun f m => eO ▸ copy_mem_span g (mem f m).1, g • σ, eA ▸ copy_mem_span g i, g • w, (encard_image_le ..).trans card, ?_, ?_,
    forall_mem_image.2 fun f m => (((mem f m).2.image g).inter (away.2.2.apply ⟨f, m⟩)).mono ?_, away.1, away.2.1, fun x m => ?_⟩
  · rw [← mul_add] at large
    rw [show ‖g • σ‖ = ‖σ‖ by simp]; linarith [excess_le (by positivity) large]
  · rw [show ‖g • w‖ = ‖w‖ by simp]; linarith
  · rintro _ ⟨⟨s, n, rfl⟩, k⟩ (m | m)
    exacts [n (g.injective (fS _ m) ▸ m), k m]
  obtain ⟨b, n, _, ⟨u, rfl⟩, e⟩ := Submodule.mem_sup.1 (cover x m)
  rw [← fO x m, ← smul_mul', ← e, smul_add, smul_mul']
  refine Submodule.add_mem_sup ?_ (dvd_mul_right ..)
  rw [← eA]; exact Submodule.span_mono (image_mul (MulDistribMulAction.toMonoidHom F g)).le (copy_mem_span g (union_empty (T * A) ▸ n))

end FormsAsCovers.Blur.Dense
