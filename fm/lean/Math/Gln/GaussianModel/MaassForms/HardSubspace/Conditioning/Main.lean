import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.UncorrelatedSubspaces
import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.WordCount
import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.Main

noncomputable section
namespace Maass.HardSubspace₂.Condition
open GaussianFoundations GaussianFoundations.TestsBoundedBy Maass.First Equiv Filter
open GaussianFoundations.Motives.Split (End Size DivHom size_iff exists_ofEnd)
open scoped Nat
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]

theorem hasUnits {Γ : TestsBoundedBy.Rules} (mat : Large K →+* Γ.R) (mor : ∀ a : Large K, SizeLe a.1 0 → Γ.mor (mat a) 0)
    (same : ∀ a b : Large K, (∀ᶠ n in atTop, a.1 n = b.1 n) → mat a = mat b) : Γ.HasUnits := fun ι _ _ _ => by
  have ex (n : ℕ) : ∃ E : ι → ι → Matrix (Fin n !) (Fin n !) K, (∀ i j x y, E i j x y = 0 ∨ E i j x y = 1) ∧
      (Fintype.card ι ≤ n → ∑ i, E i i = 1 ∧ ∀ i j k l, E i j * E k l = if j = k then E i l else 0) := by
    by_cases l : Fintype.card ι ≤ n; swap; exact ⟨0, by simp [l]⟩
    obtain ⟨m, h⟩ := Nat.dvd_factorial Fintype.card_pos l
    have e : ι × Fin m ≃ Fin n ! := Fintype.equivOfCardEq (by simp [h])
    obtain ⟨f, h⟩ : ∃ f : Matrix ι ι K →+* Matrix (Fin n !) (Fin n !) K,
        ∀ a x y, f a x y = if (e.symm x).2 = (e.symm y).2 then a (e.symm x).1 (e.symm y).1 else 0 :=
      ⟨(Matrix.reindexAlgEquiv K K e).toRingHom.comp ((Matrix.blockDiagonalRingHom ι (Fin m) K).comp (Pi.constRingHom _ _)), fun _ _ _ => rfl⟩
    refine ⟨fun i j => f (.single i j 1), fun i j x y => by simp only [h, Matrix.single_apply]; split_ifs <;> simp,
      fun _ => ⟨by rw [← map_sum, Matrix.sum_single_one, map_one], fun i j k l => ?_⟩⟩
    rw [← map_mul]; split <;> simp [*]
  choose E z h using ex
  let F i j : Large K := ⟨(E · i j), .of_zero_one (z · i j)⟩
  refine ⟨fun i j => mat (F i j), fun i j => ?_, ?_, fun i j k l => ?_⟩
  · exact mor (F i j) fun v c (l : 0 < c) => .of_forall fun n x y =>
      le_trans (by obtain h | h := z n i j x y <;> simp [F, h]) (Real.one_le_exp (by positivity))
  · rw [← map_sum, ← mat.map_one]; exact same _ _ ((eventually_ge_atTop _).mono fun n m => by simpa using (h n m).1)
  · rw [← map_mul, ← mat.map_zero, ← apply_ite]
    exact same _ _ ((eventually_ge_atTop _).mono fun n m => ((h n m).2 i j k l).trans (by split <;> rfl))

variable {L : Lin} [Ranked L] [Degrees L]

theorem exists_ends (W : Germ L) {L' : Lin} [World L'] (ρ : TestsBoundedBy.Action (W.rules 0 0) L') : ∃ (d : DivHom L L') (ρ : W.ring →+* End L'),
    (Neutral : Class L').HasSwaps ∧ (∀ I a, a.1 ∈ W.gen I → On I (ρ a).graph) ∧ (∀ a D, IsMorphism a.1 D → Size (ρ a) (d.div D)) ∧
      ∀ s t a b, SemiconjBy (W.θ ⟨swap s t, _, swap_fix s t⟩).1.1 a.1 b.1 → perm (swap s t) (ρ a).graph = (ρ b).graph := by
  have c s t : (W.rules 0 0).Const {s, t} ((W.rules 0 0).swap s t) := ⟨W.θ_mem (swap_fix s t), mor_zero.2 (W.θ _).1.2⟩
  have sq s t : (W.rules 0 0).swap s t * (W.rules 0 0).swap s t = 1 :=
    Subtype.ext (congrArg (·.1.1) (map_mul_eq_one W.θ (a := ⟨swap s t, _, swap_fix s t⟩) (b := ⟨swap s t, _, swap_fix s t⟩) (Subtype.ext (swap_mul_self s t))))
  obtain ⟨f, e⟩ := exists_ofEnd ρ.op ρ.isGraph
  refine ⟨⟨ρ.div, ρ.div_inf, ρ.divisorDegree_div⟩, f, Motives.Split.hasSwaps ρ c sq,
    fun I a m => e a ▸ ρ.on_graph (Subring.subset_closure m), fun a D m => size_iff.2 (e a ▸ ⟨ρ.bdl_graph a, (ρ.deg_graph m).ge⟩), fun s t a b h => ?_⟩
  let u := ρ.auto (c s t) (c s t) (sq s t) (sq s t)
  rw [← u.emb_eq ((ρ.isGraph _).sends.1 (ρ.swaps s t _)) (by simp)]
  refine u.emb_eq (fun x m => ?_) (by simp)
  rw [e, ρ.isGraph] at m ⊢; rw [← m]
  exact congr($(show ρ.op (Rules.swap _ s t) * ρ.op a = ρ.op b * ρ.op _ from by
    rw [← ρ.op.map_mul, ← ρ.op.map_mul]; exact congrArg ρ.op (Subtype.ext h)) _).symm

variable {H : Heights K L} {T : Letters ι} {D : ℝ} (C : Copies H T D) {I J : Finset Site}

def exchange : finitary →* ends (Neutral : Class L) where
  toFun σ := ⟨H.act (fun _ => .index σ) * C.θ σ, mul_mem
    (mor_zero.1 (show IsMorphism _ _ by simpa only [LinearMap.map_zero] using H.act_morphism (.index σ.2.choose_spec) (small_index _))) (mor_zero.1 (C.θ_morphism σ))⟩
  map_one' := Subtype.ext (by simp [H.act_one])
  map_mul' σ τ := Subtype.ext <| by
    simp only [Subgroup.coe_mul, map_mul, Ker.index_mul, ← H.mul (.index σ.2.choose_spec) (.index τ.2.choose_spec)]
    exact (C.θ_act σ (.index τ.2.choose_spec)).symm.mul_mul_mul_comm ..

theorem exchange_act (σ : finitary) {k} (h : Good I k) : SemiconjBy (exchange C σ).1 (H.act k) (H.act fun n => (k n).move σ) :=
  .mul_left (H.conj σ.2.choose_spec h) (C.θ_act σ h)

def germ : Germ L where
  gen I := {a | (∃ k, Good I k ∧ H.act k = a) ∨ ∃ σ : finitary, (∀ s ∉ I, σ.1 s = s) ∧ C.θ σ = a}
  mono _ _ l _ := Or.imp (.imp fun _ => .imp_left (·.mono l)) (.imp fun _ => .imp_left fun h s m => h s (mt (@l s) m))
  comm d := by
    rintro (⟨k, h, rfl⟩ | ⟨σ, h, rfl⟩) (⟨l, h', rfl⟩ | ⟨τ, h', rfl⟩)
    exacts [H.comm h h' d, (C.θ_act τ h).symm, C.θ_act σ h', Commute.map (x := σ) (y := τ) (Subtype.ext (Perm.Disjoint.commute fun s =>
      (not_or_of_imp (Finset.disjoint_left.1 d ·)).imp (h s) (h' s))) C.θ]
  mor := by rintro _ _ (⟨k, h, rfl⟩ | ⟨σ, -, rfl⟩); exacts [⟨_, H.act_morphism h (exists_small h.adm).choose_spec⟩, ⟨_, C.θ_morphism σ⟩]
  θ := (exchange C).toHomUnits
  θ_mem h := mul_mem (Subring.subset_closure (.inl ⟨_, .index h, rfl⟩)) (Subring.subset_closure (.inr ⟨_, h, rfl⟩))
  conj σ := by
    rintro (⟨k, h, rfl⟩ | ⟨τ, h, rfl⟩)
    · exact ⟨_, .inl ⟨_, h.move σ, rfl⟩, exchange_act C σ h⟩
    exact ⟨_, .inr ⟨σ * τ * σ⁻¹, fun s m => by simp [h (σ.1.symm s) fun h => m (Finset.mem_image.2 ⟨_, h, by simp⟩)], rfl⟩,
      SemiconjBy.mul_left (C.θ_act _ (.index σ.2.choose_spec)).symm ((SemiconjBy.conj_mk σ τ).map C.θ)⟩

theorem emb_z (σ s u) : ((germ C).θ σ).emb (C.z s u) = C.z (σ.1 s) u := by
  have k σ s : ((germ C).θ σ).emb (C.z s u) ≤ C.z (σ.1 s) u :=
    (Auto.emb_le _).2 fun x m => (C.const _ u).keeps (.index σ.2.choose_spec) _ (C.θ_z σ s u x m)
  exact eq_of_le_of_rk_le (k σ s) (by simpa using rk_mono (k σ⁻¹ (σ.1 s)))

def start : Start L where
  toGerm := germ C
  κ := ι
  T := T
  B := C.bounded.choose
  z := C.z
  neutral s u := ⟨(C.const s u).bdl, (C.const s u).ht_eq⟩
  scores s := Flag.lawSupportedIn_Icc_iff.2 ((C.bounded.choose_spec s).imp_right fun h _ l => bot_unique (((C.z s).antitone l.le).trans h.le))
  obeys := C.obeys
  semistable s := .of_unit (C.mean s) (C.semistable s)
  orthogonal := C.orthogonal
  lives s u := Germ.lives_iff.2 <| by
    rintro J d _ (⟨k, h, rfl⟩ | ⟨σ, h, rfl⟩) x m
    exacts [(C.const s u).keeps h x m, h s (by simpa using d) ▸ C.θ_z σ s u x m]
  emb_z := emb_z C

include C in
theorem existsModelWithFlag₂ [Nonempty ι] : ExistsModelWithFlag K T D := by
  have site (a : Large K) := Good.kernel (.site .factorial base) (.of_found a.2)
  have units : ((germ C).rules 0 0).HasUnits := hasUnits ((H.large base).codRestrict (germ C).ring fun a => (germ C).gen_mem (.inl ⟨_, site a, rfl⟩))
    (fun a h => show IsMorphism (H.act _) _ by simpa only [LinearMap.map_zero] using H.act_morphism (site a) ((among_kernel _ _).small (.of_found h)))
    fun a b h => Subtype.ext (H.act_congr (site a) (site b) (Nat.hyperfilter_le_atTop (h.mono fun n e => by ext; simp only [Chart.kernel, e])))
  obtain ⟨L', w, A, (y : GaussianFoundations.Flag (L'.Sub ι)), neutral, scores, obeys, semi, le⟩ := (start C).exists_model_with_semistable_flag units
  obtain ⟨d, ρ, swaps, o, size, conj⟩ := exists_ends (germ C) A
  have mem {I k} (h : Good I k) : H.act k ∈ (germ C).ring := (germ C).gen_mem (.inl ⟨k, h, rfl⟩)
  obtain ⟨f, e⟩ : ∃ f : AddMonoid.End L.M → End L', ∀ {a} m, f a = ρ ⟨a, m⟩ := ⟨_, fun m => Subtype.val_injective.extend_apply ρ 0 ⟨_, m⟩⟩
  let π : Kernels K (End L') := ⟨fun k => f (H.act k), by rw [H.act_one, e (one_mem _)]; exact ρ.map_one, fun x y h => congrArg f (H.act_congr x y h),
    fun x y => by rw [H.act_add x y, e (mem x), e (mem y), e (add_mem (mem x) (mem y)), ← map_add]; rfl,
    fun x y => by rw [H.act_comp x y, e (mem x), e (mem y), e (mul_mem (mem x) (mem y)), ← map_mul]; rfl⟩
  have z {I k D} (h : Good I k) (s : Small (fun n => .of (k n)) D) : Size (f (H.act k)) (Finsupp.linearCombination ℝ (d.div ∘ H.div) D) := by
    rw [e (mem h), ← Finsupp.apply_linearCombination]; exact size _ _ (H.act_morphism h s)
  refine ⟨L', w, {
    toMatrices := π.matrices (fun h => by simpa only [π, e (mem h)] using o _ _ (.inl ⟨_, h, rfl⟩))
      fun s t h => by simpa only [π, e (mem h), e (mem (h.move _))] using conj s t ⟨_, mem h⟩ ⟨_, mem (h.move _)⟩ (exchange_act C _ h)
    div := d.div ∘ H.div
    div_nonneg v := inf_eq_left.1 (by simpa [H.div_nonneg] using (d.div_inf 0 (H.div v)).symm)
    unit := 1
    unit_pos := one_pos
    divisorDegree_div v := (d.divisorDegree_div _).trans (H.divisorDegree_div v)
    div_inf h := by simp only [Function.comp_apply, ← d.div_inf, H.div_inf h, map_zero]
    bdl_graph R _ h := (z (.kernel R h) (exists_small (Good.kernel R h).adm).choose_spec).bundle_graph₃
    deg_graph R a _ h s := (z (.kernel R h) ((among_kernel R a).small s)).deg_eq.trans (by simp) }, rfl, swaps, y, neutral, ?_, obeys, ?_⟩
  · obtain ⟨a, b⟩ := Flag.lawSupportedIn_Icc_iff.1 scores
    exact ⟨_, top_unique (a.ge.trans (y.antitone (by simp))), b _ (lt_add_one _)⟩
  · have a := (C.norm base).trans le
    have b := Semistable.far (ι := ι) semi
    rw [Nat.card_eq_fintype_card] at b
    exact le_of_mul_le_mul_right (a.trans ((le_mul_of_one_le_left (sq_nonneg _) one_le_two).trans b)) (by simp [Fintype.card_pos])

instance [HasVolumes] [HasViews] [HasOrthogonal] : HasFlags := ⟨by
  obtain ⟨c, p, h⟩ := HasVolumes.out
  refine ⟨c / 100, by positivity, fun Z => (h Z).mono fun j h K ι _ _ _ _ _ T m s => ?_⟩
  obtain ⟨L, _, _, _, H, ⟨C⟩⟩ := HasOrthogonal.out K _ T (c * 2 ^ j) s (by positivity) fun N q =>
    HasViews.out K _ (T.power N) _ (s.power N) (by positivity) fun A P _ _ Φ v k => h K A P ι Φ v T k m s N q
  exact div_mul_eq_mul_div c 100 _ ▸ existsModelWithFlag₂ C⟩

end Maass.HardSubspace₂.Condition
