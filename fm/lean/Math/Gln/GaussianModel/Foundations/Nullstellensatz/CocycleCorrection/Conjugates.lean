import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.LabelAlgebra
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Types

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Correction
open Galois MeasureTheory Filter Topology Set Equiv Label

theorem eventually_forall {I : Type} {l : Filter I} {α : I → Type*} [∀ i, Nonempty (α i)] {p : ∀ i, α i → Prop}
    (h : ∀ a : ∀ i, α i, ∀ᶠ i in l, p i (a i)) : ∀ᶠ i in l, ∀ a, p i a :=
  (h fun i => Classical.epsilon (¬p i ·)).mono fun i k a => by_contra fun n => Classical.epsilon_spec (p := (¬p i ·)) ⟨a, n⟩ k

variable {G A : Type} [Group G] [MetricSpace G] [MeasurableSpace A] [Nonempty A]

section
variable {K Ω N : Lin} [Sited K] [Tensor Ω] [Sited N] (j : SitedFieldEmbedding K Ω)

structure Conjugates where
  N : Lin
  [tensor : Tensor N]
  σ : ℕ → SitedFieldEmbedding Ω N
  agree (m n) : (σ m).comp j = (σ n).comp j

structure Bimodule where
  N : Lin
  [sited : Sited N]
  (σ τ : SitedFieldEmbedding Ω N)
  agree : σ.comp j = τ.comp j
  indep {X Y : Ω.Sub Unit} : Indep X Y → rk (σ X ⊓ τ Y) = rk X * rk Y

attribute [instance] Conjugates.tensor Bimodule.sited

instance : Nonempty (Conjugates j) := ⟨⟨Ω, fun _ => .id Ω, fun _ _ => rfl⟩⟩
instance : Nonempty (Bimodule j) := ⟨⟨Ω, .id Ω, .id Ω, rfl, Indep.rk_inf⟩⟩

def guess (x : A → G) (ℓ : A × A → ℝ) : G := (fun p : A × A => (x p.1)⁻¹ * x p.2) (Classical.epsilon fun p => ∀ q, ℓ q ≤ ℓ p)

@[fun_prop] theorem measurable_guess {G A : Type} [Group G] [MeasurableSpace G] [Finite A] [Nonempty A] (x : A → G) : Measurable (guess x) :=
  (measurable_of_countable fun s : A × A → Prop => (x (Classical.epsilon s).1)⁻¹ * x (Classical.epsilon s).2).comp
    (f := fun (ℓ : A × A → ℝ) p => ∀ q, ℓ q ≤ ℓ p) (measurable_pi_iff.2 fun p => .forall fun q => measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) (by fun_prop)))

def difference (x : A → G) (v : Label Ω A) (σ τ : SitedFieldEmbedding Ω N) : G := guess x fun p => rk (σ (v {p.1}) ⊓ τ (v {p.2}))

structure Rigid [Fintype A] (M : MatrixGroup G) (x : A → G) (v : Label Ω A) (η δ : ℝ) : Prop where
  mul (C : Conjugates j) : ‖M (difference x v (C.σ 0) (C.σ 1) * difference x v (C.σ 1) (C.σ 2)) - M (difference x v (C.σ 0) (C.σ 2))‖ ≤ 6 * η
  far (C : Conjugates j) (s t) : 4 * η < ‖M (x s * difference x v (C.σ 0) (C.σ 1)) - M (x t)‖ → rk (C.σ 0 (v {s}) ⊓ C.σ 1 (v {t})) ≤ δ
  commute (B : Bimodule j) (s) : exc (B.σ (v {s})) (Finset.univ.sup fun t => B.σ (v {s}) ⊓ B.τ (v {t})) ≤ δ

end

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {S : Set Site} {g : Perm Site}

theorem commute_conjugates {Ω N : Lin} [Tensor Ω] [Complete Ω] [Ranked N] [Complete N] {u c : Label Ω G} (h : u.Solves c S g) (n : S.Countable)
    (d : Disjoint S (g '' S)) {σ τ : Emb Ω N} (e' : ∀ π, (c.image (perm π)).image σ = (c.image (perm π)).image τ)
    (i : ∀ X Y : Ω.Sub Unit, Indep X Y → rk (σ X ⊓ τ Y) = rk X * rk Y) :
    (u.image σ).Commute (u.image τ) := by
  have e := e' 1; rw [Label.image_one] at e
  obtain ⟨π, f, d₂₃⟩ := exists_copy n (n.image g) (n.image g) d
  have d₁₃ := (disjoint_image_iff π.injective).2 d; rw [Site.image_of_fix f] at d₁₃
  have o₂ := h.1.copy g; have o₃ := o₂.copy π
  have c₁₂ := h.1.commute o₂ d; have c₁₃ := h.1.commute o₃ d₁₃; have c₂₃ := o₂.commute o₃ d₂₃
  have q := ((solves_iff d).1 h).2
  have q' := congrArg (·.image (perm π)) q; simp only [Label.image_mul, Label.image_inv, h.1.fixed f] at q'
  have r := (isMul_iff.1 h.2).2
  have r' := congrArg (·.image (perm π)) r; simp only [Label.image_mul, h.1.fixed f] at r'
  have k₁ : u.Commute (c.image (perm π)) := q' ▸ (Label.Commute.refl u).mul_right c₁₃.inv_right
  have k₂ : (u.image (perm g)).Commute (c.image (perm π)) := q' ▸ c₁₂.symm.mul_right c₂₃.inv_right
  rw [← congrArg (·.image σ) r, ← congrArg (·.image τ) r']; simp only [Label.image_mul]
  refine .mul_left (.mul_right ?_ ?_) (.mul_right ?_ ?_)
  · rw [e, commute_image]; nth_rw 1 [← q]; exact k₁.mul_left k₂.inv_left
  · rw [e, commute_image, ← q]; exact c₁₃.mul_left c₂₃.inv_left
  · rw [← e' π, commute_image]; exact k₂
  · have j V V' := i _ _ (On.indep (o₂ V) (o₃ V') d₂₃)
    generalize (u.image (perm g)).image (perm π) = b at j; generalize u.image (perm g) = a at j
    refine fun V' => inv_iff.2 fun V m => (eq_of_le_of_rk_le (by simp) ?_).ge
    have z := rk_sup_add_inf (σ (a V) ⊓ τ (b V')) (σ (a Vᶜ) ⊓ τ (b V'))
    rw [(((a.image σ).isCompl m).disjoint.mono (inf_le_left (a := σ (a V))) (inf_le_left (a := σ (a Vᶜ)))).eq_bot, j, j, a.rk_eq m, a.rk_eq m.compl,
      ← add_mul, measureReal_add_measureReal_compl m] at z
    simpa [inf_comm] using z.ge

variable {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K E N : I → Lin} [∀ i, Sited (K i)] [∀ i, Tensor (E i)] [∀ i, Sited (N i)]
  {L Ω Ω' : Lin} [Sited L] [Tensor Ω] [Sited Ω'] (Λ : SitedUltraproduct 𝒰 K L) [Λ.Termwise] (Λ' : SitedUltraproduct 𝒰 E Ω) [Λ'.Termwise] {j : ∀ i, SitedFieldEmbedding (K i) (E i)}

omit [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [Unbounded (𝒰 : Filter I)] in
theorem image_over (Γ : SitedUltraproduct 𝒰 N Ω') [Γ.Termwise] {σ τ : ∀ i, SitedFieldEmbedding (E i) (N i)} (h : ∀ i, (σ i).comp (j i) = (τ i).comp (j i)) (c : Label L G) :
    (c.image (Λ.fEmb Λ' j).toEmb).image (Λ'.fEmb Γ σ).toEmb = (c.image (Λ.fEmb Λ' j).toEmb).image (Λ'.fEmb Γ τ).toEmb := by
  ext1 V _
  obtain ⟨X, p, e⟩ := Λ.surjective (c V)
  simp only [image_apply, ← e, Λ.fEmb_lim Λ' j p, Λ'.fEmb_lim Γ _ (supported_fEmb j p)]
  exact congrArg Γ.lim (funext fun i => fEmb_congr (h i) (X i))

theorem eventually_rigid [Complete Ω] [Fintype A] [DiscreteMeasurableSpace A] (M : MatrixGroup G) {c : Label L G} {u : Label Ω G}
    (h : u.Solves (c.image (Λ.fEmb Λ' j).toEmb) S g) (n : S.Countable) (d : Disjoint S (g '' S)) {f : G → A} (m : Measurable f) {x : A → G} {η δ : ℝ}
    (near : ∀ t, ‖M (x (f t)) - M t‖ ≤ η) (pos : 0 < δ) {v : ∀ i, Label (E i) A} (sup : ∀ V, Families.supported E (v · V))
    (lim : ∀ V, Λ'.lim (v · V) = u (f ⁻¹' V)) : ∀ᶠ i in 𝒰, Rigid (j i) M x (v i) η δ := by
  have ms s : MeasurableSet (f ⁻¹' {s}) := m (measurableSet_singleton s)
  have mul a b a' b' : ‖M (a * b) - M (a' * b')‖ ≤ ‖M a - M a'‖ + ‖M b - M b'‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub (M (a * b)) (M (a' * b)) (M (a' * b'))
  have key (C : ∀ i, Conjugates (j i)) : ∃ k : ℕ → G, ∀ a b, ∀ᶠ i in 𝒰, ‖M (difference x (v i) ((C i).σ a) ((C i).σ b)) - M ((k a)⁻¹ * k b)‖ ≤ 2 * η ∧
      ∀ s t, ‖M ((x s)⁻¹ * x t) - M ((k a)⁻¹ * k b)‖ ≤ 2 * η ∨ rk ((C i).σ a (v i {s}) ⊓ (C i).σ b (v i {t})) ≤ δ := by
    obtain ⟨N, _, _, Γ, _⟩ := exists_fUltra 𝒰 fun i => (C i).N
    let σ a := Λ'.fEmb Γ fun i => (C i).σ a
    choose k e using fun a => (h.image (σ 0)).exists_eq_map (u' := u.image (σ a).toEmb)
      (image_over Λ Λ' Γ (fun i => (C i).agree a 0) c ▸ h.image (σ a)) d
    refine ⟨k, fun a b => ?_⟩
    let Z (p : A × A) := (· * k a) ⁻¹' (f ⁻¹' {p.1}) ∩ (· * k b) ⁻¹' (f ⁻¹' {p.2})
    let ℓ i (p : A × A) := rk ((C i).σ a (v i {p.1}) ⊓ (C i).σ b (v i {p.2}))
    have t p : Tendsto (ℓ · p) 𝒰 (𝓝 (u.law.real (Z p))) := by
      have s a t := supported_fEmb (fun i => (C i).σ a) (sup {t})
      have q a t : Γ.lim (fun i => (C i).σ a (v i {t})) = u.image (σ 0).toEmb ((· * k a) ⁻¹' (f ⁻¹' {t})) := by
        rw [← Λ'.fEmb_lim Γ _ (sup _), lim]; exact (congrArg (· (f ⁻¹' {t})) (e a)).trans (Label.map_apply _ (ms t))
      have z a t := measurable_mul_const (k a) (ms t)
      have := Γ.tendsto_rk (Families.inf _ (s a p.1) (s b p.2))
      rwa [Γ.lim_inf (s ..) (s ..), q, q, ← Label.inter _ (z ..) (z ..), Label.rk_eq _ ((z ..).inter (z ..))] at this
    obtain ⟨q, hq⟩ : ∃ q, 0 < u.law (Z q) := exists_measure_pos_of_not_measure_iUnion_null (by
      rw [(iUnion_eq_univ_iff (f := Z)).2 fun z => ⟨(f (z * k a), f (z * k b)), rfl, rfl⟩]; simp)
    have ev p : ∀ᶠ i in 𝒰, ‖M ((x p.1)⁻¹ * x p.2) - M ((k a)⁻¹ * k b)‖ ≤ 2 * η ∨ ℓ i p < ℓ i q ∧ ℓ i p ≤ δ := by
      obtain z | ⟨z, (s : _ = _), (s' : _ = _)⟩ := (Z p).eq_empty_or_nonempty
      · have t' := t p; rw [z, measureReal_empty] at t'
        exact ((t'.eventually_lt (t q) (ENNReal.toReal_pos hq.ne' (by simp))).and (t'.eventually_le_const pos)).mono fun _ => .inr
      · refine .of_forall fun _ => .inl ?_
        grw [← s, ← s', show (k a)⁻¹ * k b = (z * k a)⁻¹ * (z * k b) by group, mul, M.norm_sub_inv, near, near, two_mul]
    exact (eventually_all.2 ev).mono fun i r => ⟨(r _).resolve_right fun z =>
      z.1.not_ge (Classical.epsilon_spec (Finite.exists_max (ℓ i)) q), fun s t => (r (s, t)).imp_right And.right⟩
  refine (Eventually.and (eventually_forall fun C => ?_) (.and (eventually_forall fun C => ?_)
    (eventually_forall (p := fun i (B : Bimodule (j i)) => ∀ s, exc (B.σ (v i {s})) (Finset.univ.sup fun t => B.σ (v i {s}) ⊓ B.τ (v i {t})) ≤ δ)
      fun B => ?_))).mono fun i r => ⟨r.1, r.2.1, r.2.2⟩
  · obtain ⟨k, e⟩ := key C
    filter_upwards [e 0 1, e 1 2, e 0 2] with i a b c
    grw [norm_sub_le_norm_sub_add_norm_sub _ (M ((k 0)⁻¹ * k 1 * ((k 1)⁻¹ * k 2))), mul, a.1, b.1, norm_sub_rev, mul_assoc, mul_inv_cancel_left, c.1]
    linarith
  · obtain ⟨k, e⟩ := key C
    refine (e 0 1).mono fun i a s t l => (a.2 s t).resolve_left fun b => l.not_ge ?_
    grw [← M.norm_sub_left (x s)⁻¹, inv_mul_cancel_left, norm_sub_le_norm_sub_add_norm_sub _ (M ((k 0)⁻¹ * k 1)), a.1, norm_sub_rev, b]
    linarith
  obtain ⟨N, _, Γ, _⟩ := UltraOn.exists_sited 𝒰 (.supported fun i => (B i).N)
  have := Γ.complete Families.closed_supported
  have k := commute_conjugates h n d (σ := (Λ'.fEmb Γ fun i => (B i).σ).toEmb) (τ := (Λ'.fEmb Γ fun i => (B i).τ).toEmb)
    (fun π => by rw [← Label.image_perm]; exact image_over Λ Λ' Γ (fun i => (B i).agree) _) fun X Y ⟨R, a, b⟩ => by
      obtain ⟨X, p, rfl⟩ := Λ'.surjective X; obtain ⟨Y, q, rfl⟩ := Λ'.surjective Y
      obtain ⟨π, π', T, e, e', o⟩ := Λ'.exists_apart p q a b
      replace p := Families.perm_mem _ π p; replace q := Families.perm_mem _ π' q
      rw [← e, ← e', Λ'.fEmb_lim Γ _ p, Λ'.fEmb_lim Γ _ q, ← Γ.lim_inf (supported_fEmb _ p) (supported_fEmb _ q)]
      exact tendsto_nhds_unique ((Γ.tendsto_rk (Families.inf _ (supported_fEmb _ p) (supported_fEmb _ q))).congr fun i => (B i).indep ⟨T, o i⟩)
        ((Λ'.tendsto_rk p).mul (Λ'.tendsto_rk q))
  have p s := supported_fEmb (fun i => (B i).σ) (sup {s}); have q s := supported_fEmb (fun i => (B i).τ) (sup {s})
  refine eventually_all.2 fun s => ((Γ.lim_le_iff (p s) (Families.finsetSup _ fun t _ => Families.inf _ (p s) (q t))).1 ?_).eventually_le_const pos
  obtain ⟨w, e, e'⟩ := k.exists_joint
  rw [Γ.lim_finsetSup fun t _ => Families.inf _ (p s) (q t)]
  simp only [Γ.lim_inf (p _) (q _), ← Λ'.fEmb_lim Γ _ (sup _), lim, ← Label.image_apply u, ← e, ← e', w.map_apply (ms _),
    ← w.inter (measurable_fst (ms _)) (measurable_snd (ms _))]
  rw [← event_biUnion _ _ fun t => (measurable_fst (ms s)).inter (measurable_snd (ms t))]
  refine le_of_eq ?_; congr 1; ext; simp

end GaussianFoundations.Nullstellensatz.Correction
