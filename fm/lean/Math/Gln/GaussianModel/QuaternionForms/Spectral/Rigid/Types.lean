import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.Vanishing

noncomputable section
namespace QuaternionForms.Rigid
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped NNReal ENNReal

variable {R E : Type} [NRing R] [VField E] {σ τ υ : R →ₙ+* 𝒪 E} {t : ℝ≥0 → R → ℝ} {G H : (ℝ≥0 → R → ℝ) → ℝ≥0∞} {S : Set (ℝ≥0 → R → ℝ)}

def typeOf (σ : R →ₙ+* 𝒪 E) (s : ℝ≥0) (a : R) : ℝ := vol s (σ a) / ‖(σ 1 : E)‖

def length (a : R) (t : ℝ≥0 → R → ℝ) : ℝ≥0∞ := ⨆ n : ℕ, .ofReal (n - t n a)

theorem good (σ : R →ₙ+* 𝒪 E) : Good (typeOf σ) σ := by
  refine ⟨fun s a => (mul_div_cancel_of_imp' fun z => ?_).symm⟩
  rw [← unit_mul, show σ 1 = 0 from 𝒪.ext (norm_eq_zero.1 z)]; simp

theorem IsDissection.pure [Powers R] (d : IsDissection σ τ υ) (g : Good t σ) (h : Pure t) (p : 0 < ‖(τ 1 : E)‖) (q : 0 < ‖(υ 1 : E)‖) :
    Pure (typeOf τ) ∧ Pure (typeOf υ) := by
  constructor <;> intro s r <;> obtain ⟨a, b⟩ := g.pure h s <;> rw [typeOf, (pure_iff (rank_apply_le ..)).2 ⟨?_, ?_⟩ r, mul_div_cancel_left₀ _ (by positivity)]
  · rw [← d.sub]; exact a.trans (v_le_mul_right (τ 1).v_nonneg _)
  · grw [← mul_unit (a := pw s), ← d.rank, ← d.add, mul_add, d.sub, 𝒪.coe_add, rks_add_le, 𝒪.coe_mul, rks_le_rank _ (_ * _), rank_mul_le_right] at b
    linarith
  · rw [← d.quot]; exact a.trans (v_le_mul_left (υ 1).v_nonneg _)
  · grw [← unit_mul (a := pw s), ← d.rank, ← d.add, add_mul, d.quot, 𝒪.coe_add, rks_add_le, 𝒪.coe_mul, rks_le_rank _ (_ * _), rank_mul_le_left] at b
    linarith

theorem Good.lenTo_pad (g : Good t σ) (s : ℝ≥0) (a) : lenTo s (σ a + (1 - σ 1) : E) = ‖(σ 1 : E)‖ * (s - t s a) := by
  have i : IsIdempotentElem (σ 1 : E) := congrArg 𝒪.val unit_mul
  have := vol_add (s := s) (x := σ a) (y := 1 - σ 1) unit_mul (by simp [mul_sub]) mul_unit (by simp [sub_mul])
  rw [g.vol] at this
  push_cast [Rigid.vol] at this
  rw [lenTo_of_regular (a := (1 - σ 1 : E)) v_one.ge (by simpa using i.one_sub.eq) s.coe_nonneg, rank_one_sub i] at this
  linarith

theorem Good.len_pad (g : Good t σ) (a) : len (σ a + (1 - σ 1) : E) = ‖(σ 1 : E)‖ₑ * length a t := by
  simp only [len_eq_iSup, length, ENNReal.mul_iSup]
  exact iSup_congr fun n => by simpa [ENNReal.ofReal_mul] using congrArg ENNReal.ofReal (g.lenTo_pad n a)

variable (R) in
def types : Set (ℝ≥0 → R → ℝ) := {t | ∃ (E : Type) (_ : VField E) (σ : R →ₙ+* 𝒪 E), Good t σ ∧ σ 1 = 1}

theorem Good.mem (g : Good t σ) (o : 0 < ‖(σ 1 : E)‖) : t ∈ types R :=
  let ⟨τ, g, e⟩ := g.exists_rank o zero_le_one le_rfl; ⟨E, _, τ, g, eq_one_of_rank e⟩

theorem isCompact_types : IsCompact (types R) := by
  classical
  refine (isCompact_Icc (a := 0) (b := fun (s : ℝ≥0) (_ : R) => (s : ℝ))).of_isClosed_subset (isClosed_of_closure_subset fun t m => ?_)
    fun t ⟨E, _, σ, g, o⟩ => ⟨fun s a => by simpa [g.vol, o] using vol_nonneg s (σ a), fun s a => by simpa [g.vol, o] using vol_le s (σ a)⟩
  have := mem_closure_iff_comap_neBot.1 m
  obtain ⟨U, le⟩ := Ultrafilter.exists_le ((atTop : Filter (Finset R)) ×ˢ comap ((↑) : types R → _) (𝓝 t))
  let f : Frame := default
  have (i : Finset R × types R) : ∃ (E : Type) (_ : VField E) (σ : R →ₙ+* 𝒪 E), Good i.2.1 σ ∧ σ 1 = 1 ∧
      ∀ a ∈ i.1, Lies (range f) (σ a) := by
    obtain ⟨E, _, σ, G, o⟩ := i.2.2
    obtain ⟨z, l⟩ := exists_frame fun a : i.1 => σ a
    obtain ⟨g, e⟩ := Frame.exists_smul_eq z f
    exact ⟨E, _, ⟨⟨fun a => g • σ a, by simp⟩, by simp, by simp⟩, ⟨by simp [G.vol]⟩, by simp [o],
      fun a m => ((l.apply ⟨a, m⟩).image g).mono (e ▸ (range_comp ..).ge)⟩
  choose E _ σ g o l using this
  obtain ⟨F, _, Λ, -⟩ := exists_lim U E
  obtain ⟨τ, g, e⟩ := exists_limit Λ g ((tendsto_comap.comp tendsto_snd).mono_left le) (fun a i => if a ∈ i.1 then σ i a else 1)
    (fun a => (Family.lies_of_countable (countable_range f) fun i => by split <;> simp [*]).mono (subset_univ _))
    fun a => ((tendsto_fst.mono_left le).eventually_ge_atTop {a}).mono (by simp +contextual)
  exact ⟨F, _, τ, g, by ext; simp [e, o]⟩

structure Cost (G : (ℝ≥0 → R → ℝ) → ℝ≥0∞) : Prop where
  lower : LowerSemicontinuous G
  le {E : Type} [VField E] {σ τ υ : R →ₙ+* 𝒪 E} {t : ℝ≥0 → R → ℝ} : Good t σ → IsDissection σ τ υ →
    ‖(τ 1 : E)‖ₑ * G (typeOf τ) + ‖(υ 1 : E)‖ₑ * G (typeOf υ) ≤ ‖(σ 1 : E)‖ₑ * G t

theorem Cost.add (g : Cost G) (h : Cost H) : Cost fun t => G t + H t :=
  ⟨g.lower.add h.lower, fun p d => by convert add_le_add (g.le p d) (h.le p d) using 1 <;> ring⟩

theorem Cost.mul (g : Cost G) (c : ℝ) : Cost fun t => .ofReal c * G t :=
  ⟨(ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous g.lower mul_right_mono,
    fun p d => by simp only [mul_left_comm _ (ENNReal.ofReal c), ← mul_add]; grw [g.le p d]⟩

theorem cost_typeFunctional_ofReal_apply (s : ℝ≥0) (a : R) : Cost fun t => .ofReal (t s a) := by
  refine ⟨(ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous, fun g d => ?_⟩
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← g.vol, ← (good _).vol]
  grw [← ENNReal.ofReal_add (vol_nonneg ..) (vol_nonneg ..), d.vol_le]

theorem cost_typeFunctional_length (a : R) : Cost (length a) := by
  refine ⟨lowerSemicontinuous_iSup fun _ => (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous, fun {E} _ σ τ υ t g d => ?_⟩
  have p : (σ a + (1 - σ 1)) * τ 1 = τ a := by simp [add_mul, sub_mul, d.sub]
  have q : (1 - τ 1) * (σ a + (1 - σ 1)) + τ 1 = υ a + (1 - υ 1) := by rw [eq_sub_of_add_eq d.add]; simp [mul_add, mul_sub, sub_mul, d.quot]; abel
  rw [← g.len_pad, ← (good _).len_pad, ← (good _).len_pad]
  apply_fun 𝒪.val at p q
  push_cast at p q
  rw [len_triangular (a := (σ a + (1 - σ 1) : E)) (e := τ 1) (congrArg 𝒪.val unit_mul) (by simp) 
    (by rw [assoc p]; simp [sub_mul, ← 𝒪.coe_mul]) (σ a + (1 - σ 1)).v_nonneg, p, q]

structure Face (S : Set (ℝ≥0 → R → ℝ)) : Prop where
  nonempty : S.Nonempty
  compact : IsCompact S
  mem {E : Type} [VField E] {σ τ υ : R →ₙ+* 𝒪 E} {t : ℝ≥0 → R → ℝ} : t ∈ S → Good t σ → IsDissection σ τ υ → 0 < ‖(τ 1 : E)‖ → 0 < ‖(υ 1 : E)‖ →
    typeOf τ ∈ S ∧ typeOf υ ∈ S

theorem Face.exists_min (f : Face S) (c : Cost G) : ∃ t ∈ S, IsMinOn G S t ∧ Face (S ∩ G ⁻¹' Iic (G t)) := by
  obtain ⟨t, m, h⟩ := (c.lower.lowerSemicontinuousOn S).exists_isMinOn f.nonempty f.compact
  refine ⟨t, m, h, ⟨t, m, le_refl (G t)⟩, f.compact.inter_right (c.lower.isClosed_preimage _), fun {E} _ σ τ υ r ⟨m, (l : G r ≤ _)⟩ g d p q => ?_⟩
  obtain ⟨a, b⟩ := f.mem m g d p q
  obtain e | e := eq_or_ne (G t) ∞
  · simp [a, b, e]
  have k := c.le g d
  grw [l, ← ofReal_norm (σ 1 : E), ← d.rank, ENNReal.ofReal_add_le, ofReal_norm, ofReal_norm, add_mul] at k
  have A : G t ≤ _ := h a
  have B : G t ≤ _ := h b
  have K {x : E} {y z : ℝ≥0∞} (p : 0 < ‖x‖) (n : z ≠ ∞) (l : ‖x‖ₑ * y + z ≤ ‖x‖ₑ * G t + z) : y ≤ G t :=
    (ENNReal.mul_le_mul_iff_right (by simpa using p) enorm_ne_top).1 (ENNReal.le_of_add_le_add_right n l)
  exact ⟨⟨a, K p (by finiteness) (le_trans (by gcongr) k)⟩,
    b, K (z := ‖(τ 1 : E)‖ₑ * G t) q (by finiteness) (by simp only [add_comm _ (‖(τ 1 : E)‖ₑ * G t)]; exact le_trans (by gcongr) k)⟩

variable [Powers R]

theorem Face.exists_rigid (f : Face S) (pure : ∀ t ∈ S, Pure t) : ∃ t ∈ S, IsRigid t := by
  obtain ⟨M, l, f, min⟩ := zorn_superset_nonempty {S | Face S} (fun C h c ⟨S, m⟩ => by
    have : Nonempty C := ⟨S, m⟩
    exact ⟨⋂₀ C, ⟨IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed (IsChain.directedOn (r := (· ≥ ·)) c.symm)
      (fun _ m => (h m).nonempty)
      (fun _ m => (h m).compact) fun _ m => (h m).compact.isClosed,
      (h m).compact.of_isClosed_subset (isClosed_sInter fun _ m => (h m).compact.isClosed) (sInter_subset_of_mem m),
      fun k g d p q => forall₂_and.1 fun S m => (h m).mem (k S m) g d p q⟩, fun _ => sInter_subset_of_mem⟩) S f
  have le {t r} (p : t ∈ M) (q : r ∈ M) s a : ENNReal.ofReal (t s a) ≤ .ofReal (r s a) :=
    let ⟨_, _, h, k⟩ := Face.exists_min f (cost_typeFunctional_ofReal_apply s a); le_trans (min k inter_subset_left p).2 (h q)
  obtain ⟨t, m⟩ := f.nonempty
  refine ⟨t, l m, pure t (l m), fun {E} _ σ τ υ g d => ?_⟩
  have Z (τ : R →ₙ+* 𝒪 E) : 0 < ‖(τ 1 : E)‖ ∨ τ = 0 := (lt_or_ge ..).imp_right fun z => NonUnitalRingHom.ext fun a => by
    rw [← unit_mul, show τ 1 = 0 from 𝒪.ext (norm_le_zero_iff.1 z)]; simp
  obtain p | rfl := Z τ
  · obtain q | rfl := Z υ
    · have K {τ : R →ₙ+* 𝒪 E} (h : Good (typeOf τ) τ) (k : typeOf τ ∈ M) : Good t τ := by
        convert h; ext s a
        exact (ENNReal.ofReal_eq_ofReal_iff (nonneg_of_mul_nonneg_right (g.vol s a ▸ vol_nonneg ..) (d.rank ▸ add_pos p q))
          (div_nonneg (vol_nonneg ..) (norm_nonneg _))).1 ((le m k s a).antisymm (le k m s a))
      exact (f.mem m g d p q).imp (K (good _)) (K (good _))
    · exact ⟨NonUnitalRingHom.ext (f := σ) (g := τ) (fun a => by simp [← d.sub a, show τ 1 = σ 1 by simpa using d.add]) ▸ g, .zero⟩
  · exact ⟨.zero, NonUnitalRingHom.ext (f := σ) (g := υ) (fun a => by simp [← d.quot a, show υ 1 = σ 1 by simpa using d.add]) ▸ g⟩

theorem Cost.exists_rigid (c : Cost G) (m : t ∈ types R) (p : Pure t) : ∃ r ∈ types R, IsRigid r ∧ G r ≤ G t := by
  obtain ⟨_, _, h, f⟩ := Face.exists_min (S := types R ∩ {t | Pure t}) ⟨⟨t, m, p⟩, isCompact_types.inter_right (by
    simp only [Pure, ofPred_forall]; exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)),
    fun m g d p q => (d.pure g m.2 p q).imp (.intro ((good _).mem p)) (.intro ((good _).mem q))⟩ c
  obtain ⟨r, k, p⟩ := f.exists_rigid fun _ m => m.1.2
  exact ⟨r, k.1.1, p, le_trans k.2 (h ⟨m, ‹_›⟩)⟩

end QuaternionForms.Rigid
