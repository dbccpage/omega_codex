import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory.CompatibleMorphismClassesNoise
open Filter Function Fibre Index

variable [StateTheory] [NoisesExist] {I : Index} {S : I → System} {φ : Fibre I S}
  {R M M' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M']
  {n n' t t' e : I → ℕ} {ν τ τ' a ε : ℝ} {m : I → ℤ} {Y : ∀ i, (S i).Boxes R M} {Y' : ∀ i, (S i).Boxes R M'}
  {f : I → M →ₗ[R] M'} {x y : φ.Hat R M}

local notation "𝐍" Y:max n:max t:max => Fibre.N φ fun i => Y i (n i) (t i)
local notation "𝐝" n:max t:max => Fibre.hom φ fun i => Res.down R M (n i) (t i)

theorem le_add_left' (n t : I → ℕ) : n ≤ fun i => t i + n i := fun _ => Nat.le_add_left ..
theorem le_add_right' (n t : I → ℕ) : n ≤ fun i => n i + t i := fun _ => Nat.le_add_right ..

theorem down_down (h : n' ≤ n) (k : t ≤ n') (z : φ.E fun i => Res R M (n i)) : (𝐝 n' t) ((𝐝 n n') z) = (𝐝 n t) z := by
  rw [hom_hom]; simp only [Res.down_comp (h _) (k _)]

theorem proj_smul (n : I → ℕ) (m : I → ℤ) (x : φ.Hat R M) :
    φ.proj n (m • x) = φ.hom (fun i => Res.map (n i) (m i • .id : M →ₗ[R] M)) (φ.proj n x) := proj_act ..

theorem proj_eq_zero_of_pow (hn : I.Modulus n) (z : φ.proj n ((fun i => (Adic.L R : ℤ) ^ e i) • x) = 0) :
    φ.proj (fun i => n i - e i) x = 0 := by
  rw [proj_smul] at z
  rw [← down_proj hn fun _ => Nat.sub_le ..]
  refine hom_eq_zero_of_ker (.of_forall fun i y h => Res.pow_nsmul_eq_zero_iff.1 ?_) z
  rw [Res.map_zsmul, Res.map_id] at h
  rw [← natCast_zsmul, Nat.cast_pow]; exact h

theorem smul_eq_zero (s : I.IntSize m a) (z : m • x = 0) : x = 0 := by
  obtain ⟨e, _, se, -, dv⟩ := s.exists_dvd_pow R
  obtain ⟨c, hc⟩ := I.skolem (α := fun _ => R) dv
  have : (fun i => (Adic.L R : ℤ) ^ e i) • x = 0 := by
    rw [← (φ.act fun i => (c i • .id : M →ₗ[R] M)).map_zero, ← z, smul_def, smul_def, act_act]
    refine DFunLike.congr_fun (act_congr (hc.mono fun i h => ?_)) x
    ext; simp [← Int.cast_smul_eq_zsmul R, h, mul_smul, smul_comm (c i)]
  refine Hat.ext fun n hn => ?_
  rw [map_zero]
  exact proj_eq_zero_of_le ((hn.add se.modulus).mono fun _ => Nat.sub_le ..) (fun i => (Nat.add_sub_cancel ..).ge)
    (proj_eq_zero_of_pow (e := e) (hn.add se.modulus) (by rw [this, map_zero]))

section
variable (l : φ.IsLattice Y)
include l

theorem dim_N (hn : I.Modulus n) (le : t ≤ n) (s : I.PowSize R t τ) : dim (𝐍 Y n t) = Module.finrank R M * τ := by
  rw [(l.box n t hn le).dim_N, (l.box n t hn le).rk_id]
  exact Index.lim_eq (s.index_ker_down M le).tendsto

theorem N_mono (hn : I.Modulus n) (le : t ≤ n) (le' : t' ≤ n) (s : I.PowSize R t τ) (s' : I.PowSize R t' τ') (h : τ ≤ τ') :
    𝐍 Y n t ≤ 𝐍 Y n t' :=
  ((l.box n t hn le).N_le_iff (l.box n t' hn le').toState).2 <| by
    simpa using l.smul (fun _ => 1) 0 (.const _) n t t' hn le le' ((s.div s').sizeLE.mono (by linarith))

theorem N_inj (hn : I.Modulus n) (le : n' ≤ n) (le' : t ≤ n') {z} (h : z ∈ 𝐍 Y n t) (e : (𝐝 n n') z = 0) : z = 0 :=
  (l.box n t hn (le'.trans le)).eq_zero (.of_forall fun i => Res.ker_down_le (le i) (le' i)) h e

theorem N_down (hn : I.Modulus n) (le : n' ≤ n) (le' : t ≤ n') : (𝐍 Y n t).map (𝐝 n n') = 𝐍 Y n' t := by
  have b := l.box n t hn (le'.trans le)
  have b' := l.box n' t (hn.mono le) le'
  obtain ⟨τ, s⟩ := (hn.mono (le'.trans le)).exists_powSize R
  refine (b.def_N.map _).eq_of_dim_le b'.def_N
    (AddSubgroup.map_le_iff_le_comap.2 ((b.mor_iff b'.toState).1 (l.down n n' t hn le le'))) ?_
  rw [(b.def_N.dim_map_eq_iff _).2 fun _ => N_inj l hn le le', dim_N l hn (le'.trans le) s, dim_N l (hn.mono le) le' s]

theorem mem_ball_of (s : I.PowSize R t (max τ 0)) (hn : I.Modulus n) (le : t ≤ n)
    (h : ∀ k, I.Modulus k → n ≤ k → φ.proj k x ∈ 𝐍 Y k t) : x ∈ φ.ball Y τ := mem_ball.2 fun k t' hk le' s' => by
  have big := hk.add hn
  rw [← N_down l big (le_add_right' k n) le']
  exact ⟨_, N_mono l big (le.trans (le_add_left' n k)) (le'.trans (le_add_right' k n)) s s' le_rfl (h _ big (le_add_left' n k)),
    down_proj big (le_add_right' k n) x⟩

theorem map_proj (hn : I.Modulus n) (le : t ≤ n) (s : I.PowSize R t τ) : (φ.ball Y τ).map (φ.proj n) = 𝐍 Y n t := by
  have s0 : I.PowSize R t (max τ 0) := by rwa [max_eq_left s.pow_nonneg]
  refine le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun x h => mem_ball.1 h n t hn le s0) fun x₀ h₀ => ?_
  have lift {K} (hK : I.Modulus K) (h : n ≤ K) : ∃ z ∈ 𝐍 Y K t, (𝐝 K n) z = x₀ := (N_down l hK h le).ge h₀
  have same {K K'} (hK : I.Modulus K) (h : K' ≤ K) (h' : n ≤ K') {w z} (hw : w ∈ 𝐍 Y K t) (hz : z ∈ 𝐍 Y K' t)
      (ew : (𝐝 K n) w = x₀) (ez : (𝐝 K' n) z = x₀) : (𝐝 K K') w = z :=
    sub_eq_zero.1 (N_inj l (hK.mono h) h' le (sub_mem ((N_down l hK h (le.trans h')).le ⟨w, hw, rfl⟩) hz)
      (by rw [map_sub, down_down h h', ew, ez, sub_self]))
  have ex (k : {k // I.Modulus k}) : ∃ y, ∀ K, I.Modulus K → n ≤ K → k.1 ≤ K → ∀ z ∈ 𝐍 Y K t, (𝐝 K n) z = x₀ →
      (𝐝 K k.1) z = y := by
    obtain ⟨z₁, h₁, e₁⟩ := lift (hn.add k.2) (le_add_right' _ _)
    refine ⟨φ.hom (fun i => Res.down R M (n i + k.1 i) (k.1 i)) z₁, fun K hK a b z hz ez => ?_⟩
    have big := hK.add (hn.add k.2)
    obtain ⟨w, hw, ew⟩ := lift big (a.trans (le_add_right' _ _))
    rw [← same big (le_add_right' _ _) a hw hz ew ez, ← same big (le_add_left' _ _) (le_add_right' _ _) hw h₁ ew e₁]
    exact (down_down (le_add_right' _ _) b w).trans (down_down (le_add_left' _ _) (le_add_left' _ _) w).symm
  choose y hy using ex
  let x : φ.Hat R M := (⟨y, fun k k' h => by
    obtain ⟨z, hz, ez⟩ := lift (hn.add k.2) (le_add_right' _ _)
    rw [← hy k _ (hn.add k.2) (le_add_right' _ _) (le_add_left' _ _) z hz ez,
      ← hy k' _ (hn.add k.2) (le_add_right' _ _) (h.trans (le_add_left' _ _)) z hz ez]
    exact down_down (le_add_left' _ _) h z⟩ : φ.limitGroup R M)
  have key (K) (hK : I.Modulus K) (h : n ≤ K) (z) (hz : z ∈ 𝐍 Y K t) (ez : (𝐝 K n) z = x₀) : φ.proj K x = z :=
    (proj_apply hK x).trans ((hy ⟨K, hK⟩ K hK h le_rfl z hz ez).symm.trans (by simp))
  exact ⟨x, mem_ball_of l s0 hn le fun K hK h => let ⟨z, hz, ez⟩ := lift hK h; key K hK h z hz ez ▸ hz,
    key n hn le_rfl x₀ h₀ (by simp)⟩

theorem ball_mono : Monotone (φ.ball Y) := fun τ _ h _ hx => mem_ball.2 fun n _ hn le s' =>
  let ⟨t, l', s⟩ := s'.exists_pow_le (le_max_right τ 0) (max_le_max_right 0 h)
  N_mono l hn (l'.trans le) le s s' (max_le_max_right 0 h) (mem_ball.1 hx n t hn (l'.trans le) s)

theorem eq_zero (s : I.PowSize R n ν) (hx : x ∈ φ.ball Y τ) (le : τ ≤ ν) (z : φ.proj n x = 0) : x = 0 :=
  Hat.ext fun k hk => by
    have big := s.modulus.add hk
    rw [map_zero]
    exact proj_eq_zero_of_le big (le_add_left' _ _) <| N_inj l big (le_add_right' _ _) le_rfl
      (mem_ball.1 (ball_mono l le hx) _ n big (le_add_right' _ _) (by rwa [max_eq_left s.pow_nonneg]))
      ((down_proj big (le_add_right' _ _) x).trans z)

theorem nonpos (le : τ ≤ 0) : φ.ball Y τ = ⊥ := le_bot_iff.1 fun _ hx =>
  eq_zero l (n := fun _ => 0) (HasSize.one.cast (by simp) rfl) hx le <| (hom_id _).symm.trans
    (hom_eq_zero (.of_forall fun _ => AddMonoidHom.ext fun _ => Subsingleton.elim ..) _)

theorem def_proj (hn : I.Modulus n) (τ : ℝ) : Def ((φ.ball Y τ).map (φ.proj n)) := by
  rcases le_total τ 0 with h | h
  · simp [nonpos l h]
  obtain ⟨t, s⟩ := I.exists_powSize R h
  have big := hn.add s.modulus
  rw [← map_proj_down _ big (le_add_right' _ _), map_proj l big (le_add_left' _ _) s]
  exact (l.box _ t big (le_add_left' _ _)).def_N.map _

theorem dim_proj (s : I.PowSize R n ν) (h : 0 ≤ τ) (le : τ ≤ ν) : dim ((φ.ball Y τ).map (φ.proj n)) = Module.finrank R M * τ := by
  obtain ⟨t, le, st⟩ := s.exists_pow_le h le
  rw [map_proj l s.modulus le st, dim_N l s.modulus le st]

theorem hdim_ball_eq_finrank_mul (h : 0 ≤ τ) : φ.hdim (φ.ball Y τ) = Module.finrank R M * τ := by
  obtain ⟨t, s⟩ := I.exists_powSize R h
  refine IsGreatest.csSup_eq (s := .range _) ⟨⟨⟨t, s.modulus⟩, dim_proj l s h le_rfl⟩, Set.forall_mem_range.2 fun k => ?_⟩
  obtain ⟨ν, sk⟩ := k.2.exists_powSize R
  have big := sk.pow_add s
  rw [← dim_proj l big h (le_add_of_nonneg_left sk.pow_nonneg), ← map_proj_down _ big.modulus (le_add_right' _ _)]
  exact (def_proj l big.modulus τ).dim_map_le _

theorem bdd_iff (l' : φ.IsLattice Y') : φ.Bdd Y Y' f a ↔ ∀ τ, ∀ x ∈ φ.ball Y τ, φ.act f x ∈ φ.ball Y' (τ + a) := by
  constructor
  · intro h τ x hx
    rcases le_total τ 0 with h0 | h0
    · rw [show x = 0 from (nonpos l h0).le hx, map_zero]; exact zero_mem _
    obtain ⟨t, s⟩ := I.exists_powSize R h0
    obtain ⟨t', s'⟩ := I.exists_powSize R (le_max_right (τ + a) 0)
    refine mem_ball_of l' s' (s.modulus.add s'.modulus) (le_add_left' _ _) fun k hk le => ?_
    have a₁ := (le_add_right' t t').trans le
    have a₂ := (le_add_left' t' t).trans le
    rw [proj_act]
    exact ((l.box k t hk a₁).mor_iff (l'.box k t' hk a₂).toState).1
      (h k t t' hk a₁ a₂ ((s.div s').sizeLE.mono (by grind))) _ ((map_proj l hk a₁ s).le ⟨x, hx, rfl⟩)
  · intro h n t t' hn le le' z
    obtain ⟨τ, s⟩ := (hn.mono le).exists_powSize R
    obtain ⟨τ', s'⟩ := (hn.mono le').exists_powSize R
    rw [(l.box n t hn le).mor_iff (l'.box n t' hn le').toState, ← map_proj l hn le s, ← map_proj l' hn le' s']
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ball_mono l' (by linarith [(s.div s').sizeLE_iff.1 z]) (h τ x hx), proj_act ..⟩

theorem smul_mem (s : I.SizeLE (fun i => m i) a) (hx : x ∈ φ.ball Y τ) (le : τ + a ≤ τ') : m • x ∈ φ.ball Y τ' :=
  ball_mono l le ((bdd_iff l l).1 (l.smul m a s) τ x hx)

local notation "𝐏" n:max τ:max => AddSubgroup.map (Fibre.proj φ n) (Fibre.ball φ Y τ)
local notation "𝐦" n:max m:max => Fibre.hom φ fun i => Res.map (n i) (m i • LinearMap.id : M →ₗ[R] M)

theorem split (s : I.IntSize m a) (h : 0 ≤ τ) (sn : I.PowSize R n (τ + a))
    (big : Module.finrank R M * (τ + a) ≤ dim (𝐏 n a ⊔ (𝐏 n τ).map (𝐦 n m))) :
    (∀ x ∈ φ.ball Y (τ + a), ∃ y ∈ φ.ball Y a, ∃ z ∈ φ.ball Y τ, x = y + m • z) ∧
      ∀ z ∈ φ.ball Y τ, m • z ∈ φ.ball Y a → z = 0 := by
  have a0 := s.int_nonneg
  have d := def_proj l sn.modulus
  have dm : Def ((𝐏 n τ).map (𝐦 n m)) := (d τ).map _
  constructor
  · intro x hx
    have := ((d a).sup dm).eq_of_dim_le (d (τ + a)) (sup_le (AddSubgroup.map_mono (ball_mono l (by linarith)))
      (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, smul_mem l s.int_sizeLE hz le_rfl, proj_smul ..⟩))
      (by rwa [dim_proj l sn (by linarith) le_rfl])
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, e⟩ := AddSubgroup.mem_sup.1 (this.ge ⟨x, hx, rfl⟩)
    exact ⟨y, hy, z, hz, sub_eq_zero.1 (eq_zero l sn (sub_mem hx (add_mem (ball_mono l (by linarith) hy)
      (smul_mem l s.int_sizeLE hz le_rfl))) le_rfl (by rw [map_sub, map_add, proj_smul, e, sub_self]))⟩
  · intro z hz k
    have e := HasDim.modular (d a) dm
    have da := dim_proj l sn a0 (by linarith)
    have dτ := dim_proj l sn h (by linarith)
    have le : dim ((𝐏 n τ).map (𝐦 n m)) ≤ _ := (d τ).dim_map_le _
    have := ((d a).inf dm).dim_nonneg
    exact eq_zero l sn hz (by linarith) <| ((d τ).dim_map_eq_iff _).1 (le.antisymm (by linarith)) _ ⟨z, hz, rfl⟩ <|
      (((d a).inf dm).eq_bot (by linarith)).le (AddSubgroup.mem_inf.2 ⟨⟨_, k, proj_smul ..⟩, _, ⟨z, hz, rfl⟩, rfl⟩)

theorem divide_pow (s : I.PowSize R e a) (hx : x ∈ φ.ball Y (τ + a)) :
    ∃ y ∈ φ.ball Y a, ∃ z ∈ φ.ball Y τ, x = y + (fun i => (Adic.L R : ℤ) ^ e i) • z := by
  rcases le_total τ 0 with h | h
  · exact ⟨x, ball_mono l (by linarith) hx, 0, zero_mem _, by simp⟩
  have a0 := s.pow_nonneg
  obtain ⟨n, sn⟩ := I.exists_powSize R (add_nonneg h a0)
  refine (split l s.intSize_pow h sn ?_).1 x hx
  have d := def_proj l sn.modulus
  have k := HasDim.modular (d a) ((d τ).map fun i => Res.map (n i) ((Adic.L R : ℤ) ^ e i • .id : M →ₗ[R] M))
  rw [((d τ).dim_map_eq_iff _).2, le_bot_iff.1 (_ : _ ⊓ _ ≤ ⊥), dim_proj l sn a0 (by linarith), dim_proj l sn h (by linarith),
    HasDim.dim_bot] at k
  · linarith
  · rintro _ ⟨⟨y, hy, rfl⟩, _, ⟨z, -, rfl⟩, q⟩
    obtain ⟨t, le, st⟩ : ∃ t, (t ≤ n ∧ t ≤ e) ∧ I.PowSize R t a :=
      ⟨_, ⟨fun _ => min_le_left .., fun _ => min_le_right ..⟩, (sn.pow_min s).cast (fun _ => rfl) (by grind)⟩
    suffices φ.proj t y = 0 by simp [eq_zero l st hy le_rfl this]
    rw [← down_proj sn.modulus le.1, ← q, ← proj_smul n fun i => (Adic.L R : ℤ) ^ e i, down_proj sn.modulus le.1]
    exact proj_eq_zero_of_le s.modulus le.2 (proj_pow_smul ..)
  · rintro _ ⟨z, hz, rfl⟩ q
    rw [eq_zero l (sn.pow_sub s) hz (by simp) (proj_eq_zero_of_pow sn.modulus ((proj_smul ..).trans q)), map_zero]

theorem div (s : I.PowSize R n ν) (hx : x ∈ φ.ball Y τ) (z : φ.proj n x = 0) :
    ∃ y ∈ φ.ball Y (τ - ν), (fun i => (Adic.L R : ℤ) ^ n i) • y = x := by
  obtain ⟨y, hy, w, hw, rfl⟩ := divide_pow l (τ := τ - ν) (x := x) s (by simpa)
  rw [map_add, proj_pow_smul, add_zero] at z
  exact ⟨w, hw, by rw [eq_zero l s hy le_rfl z, zero_add]⟩

theorem span {B : AddSubgroup (φ.Hat R M)} (pos : 0 < ε) (le : ε ≤ τ)
    (h : ∀ m : I → ℤ, I.SizeLE (fun i => m i) (τ - ε) → ∀ x ∈ φ.ball Y ε, m • x ∈ B) : φ.ball Y τ ≤ B := by
  obtain ⟨k, hk⟩ := Archimedean.arch (τ - ε) pos
  induction k generalizing τ B with
  | zero =>
    intro x hx
    simpa using h 1 ((SizeLE.const ((1 : ℤ) : ℝ)).mono (by linarith)) x (ball_mono l (by simpa using hk) hx)
  | succ k ih =>
    intro x hx
    obtain ⟨e, s⟩ := I.exists_powSize R (le_min pos.le (sub_nonneg.2 le))
    obtain ⟨y, hy, z, hz, rfl⟩ := divide_pow l (τ := τ - min ε (τ - ε)) (x := x) s (by simpa)
    refine add_mem (by simpa using h 1 ((SizeLE.const ((1 : ℤ) : ℝ)).mono (by linarith)) y (ball_mono l (min_le_left ..) hy)) ?_
    have := nsmul_nonneg pos.le k
    suffices z ∈ B.comap (φ.act fun i => ((Adic.L R : ℤ) ^ e i • .id : M →ₗ[R] M)) by
      rwa [AddSubgroup.mem_comap, ← smul_def] at this
    rw [succ_nsmul] at hk
    refine ih (τ := τ - min ε (τ - ε)) (by linarith [min_le_right ε (τ - ε)]) (fun m sm w hw => ?_)
      (by rcases min_choice ε (τ - ε) with h | h <;> linarith) hz
    rw [AddSubgroup.mem_comap, ← smul_def, smul_smul]
    exact h _ ((s.sizeLE.mul sm).cast (by simp) (by linarith)) w hw

theorem split' (s : I.IntSize m a) (τ : ℝ) :
    (∀ x ∈ φ.ball Y (τ + a), ∃ y ∈ φ.ball Y a, ∃ z ∈ φ.ball Y τ, x = y + m • z) ∧
      ∀ z ∈ φ.ball Y τ, m • z ∈ φ.ball Y a → z = 0 := by
  rcases le_or_gt τ 0 with h | h
  · exact ⟨fun x hx => ⟨x, ball_mono l (by linarith) hx, 0, zero_mem _, by simp⟩, fun z hz _ => (nonpos l h).le hz⟩
  have a0 := s.int_nonneg
  obtain ⟨n, sn⟩ := I.exists_powSize R (add_nonneg h.le a0)
  refine split l s h.le sn ?_
  have d := def_proj l sn.modulus
  have dc : Def (𝐏 n a ⊔ (𝐏 n τ).map (𝐦 n m)) := (d a).sup ((d τ).map _)
  set C := 𝐏 n a ⊔ (𝐏 n τ).map (𝐦 n m)
  have lim : Tendsto (fun ε : ℝ => dim C + Module.finrank R M * ε) (nhdsWithin 0 (.Ioi 0)) (nhds (dim C)) :=
    ((by fun_prop : Continuous fun ε : ℝ => dim C + Module.finrank R M * ε).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_of_mem (Ioc_mem_nhdsGT h) fun ε ⟨pos, le⟩ => ?_)
  have inc : 𝐏 n (τ + a) ≤ 𝐏 n (a + ε) ⊔ C := by
    refine AddSubgroup.map_le_iff_le_comap.2 (span l pos (by linarith) fun k sk x hx => ?_)
    have sr : I.SizeLE (fun i => (k i % m i : ℤ)) a := s.sizeLE.of_le <| s.int_ne.mono fun i ne => by
      exact_mod_cast (abs_of_nonneg (Int.emod_nonneg (k i) ne)).trans_le (Int.emod_lt_abs _ ne).le
    have sq : I.SizeLE (fun i => (k i / m i : ℤ)) (τ - ε) :=
      (((sk.sub (sr.mono (by linarith))).mul s.inv.sizeLE).mono (by linarith)).of_abs_le <| s.int_ne.mono fun i ne => by
        rw [Int.emod_def]; simp [abs_mul, mul_right_comm _ _ |(m i : ℝ)|⁻¹, ne]
    rw [show k = (fun i => k i % m i) + m * fun i => k i / m i from funext fun i => (Int.emod_add_mul_ediv ..).symm, add_smul,
      mul_smul, AddSubgroup.mem_comap, map_add, proj_smul n m]
    exact AddSubgroup.add_mem_sup ⟨_, smul_mem l sr hx (by linarith), rfl⟩
      (AddSubgroup.mem_sup_right ⟨_, ⟨_, smul_mem l sq hx (by linarith), rfl⟩, rfl⟩)
  have h₁ := (d _).dim_mono ((d _).sup dc) inc
  have h₂ := (d a).dim_mono ((d (a + ε)).inf dc) (le_inf (AddSubgroup.map_mono (ball_mono l (by linarith))) le_sup_left)
  linarith [HasDim.modular (d (a + ε)) dc, dim_proj l sn a0 (by linarith), dim_proj l sn (by linarith) le_rfl,
    dim_proj l sn (τ := a + ε) (by linarith) (by linarith)]

theorem cancel (s : I.IntSize m a) (hy : y ∈ φ.ball Y τ') (h : m • y ∈ φ.ball Y (τ + a)) : y ∈ φ.ball Y τ := by
  obtain ⟨w, hw, z, hz, e⟩ := (split' l s τ).1 _ h
  have := (split' l s (max τ τ')).2 (y - z) (sub_mem (ball_mono l (le_max_right ..) hy) (ball_mono l (le_max_left ..) hz))
    (by simpa [smul_sub, e])
  rwa [sub_eq_zero.1 this]

theorem le_of_forall {A} (p : φ.Inside Y A) (h : ∀ ε > 0, A ≤ φ.ball Y (τ + ε)) : A ≤ φ.ball Y τ := by
  rcases lt_or_ge τ 0 with h0 | h0
  · exact ((h _ (neg_pos.2 h0)).trans (nonpos l (by simp)).le).trans bot_le
  obtain ⟨n, sn⟩ := I.exists_powSize R (add_nonneg h0 zero_le_one)
  have d := def_proj l sn.modulus
  have dA := p.proj n sn.modulus
  have lim : Tendsto (fun ε : ℝ => Module.finrank R M * ε) (nhdsWithin 0 (.Ioi 0)) (nhds 0) :=
    ((by fun_prop : Continuous fun ε : ℝ => Module.finrank R M * ε).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have := (dA.le_iff (d τ)).2 <| ge_of_tendsto lim <| eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun ε ⟨pos, le⟩ => by
    have := (dA.sup (d τ)).dim_mono (d (τ + ε))
      (sup_le (AddSubgroup.map_mono (h ε pos)) (AddSubgroup.map_mono (ball_mono l (by linarith))))
    unfold HasDim.excess
    linarith [dim_proj l sn h0 (by linarith), dim_proj l sn (τ := τ + ε) (by linarith) (by linarith)]
  intro x hx
  obtain ⟨y, hy, e⟩ := this ⟨x, hx, rfl⟩
  rwa [sub_eq_zero.1 (eq_zero l sn (sub_mem (h 1 one_pos hx) (ball_mono l (by linarith) hy)) le_rfl (by simp [e]))]

theorem N_self (hn : I.Modulus n) : 𝐍 Y n n = φ.N fun i => (S i).whole (Res R M (n i)) (-1) := by
  have b := l.box n n hn le_rfl
  have w := box_whole (φ := φ) (hn.sample_res R M)
  refine b.def_N.eq_of_dim_le w.def_N ((b.N_le_iff w.toState).2 b.mor_whole) ?_
  rw [b.dim_N, w.dim_N, b.rk_id, w.rk_id]; simp

theorem hasSize_index (hn : I.Modulus n) {Z : I → Type} [∀ i, AddCommGroup (Z i)] (g : ∀ i, Res R M (n i) →+ Z i) :
    I.HasSize (fun i => (g i).ker.index) (dim ((𝐍 Y n n).map (φ.hom g))) := by
  have h := hn.sample_res R M
  obtain ⟨a, -, s⟩ := (h.of_surjective (fun i => QuotientAddGroup.mk' (g i).ker) fun _ =>
    QuotientAddGroup.mk'_surjective _).exists_hasSize
  rw [N_self l hn, (state_whole h zero_le_one).dim_map_N, rk_whole h, one_mul]
  exact s.cast (fun _ => rfl) (Index.lim_eq s.tendsto).symm

theorem dim_range (f : I → M' →ₗ[R] M) (hn : I.Modulus n) (le : t ≤ n) (s : I.PowSize R t τ) :
    dim (𝐍 Y n t ⊓ (φ.hom fun i => Res.map (n i) (f i)).range) ≤ Module.finrank R M' * τ := by
  have d := (l.box n t hn le).def_N.inf_range fun i => Res.map (n i) (f i)
  have d' := (l.box t t s.modulus le_rfl).def_N
  rw [← (d.dim_map_eq_iff fun i => Res.down R M (n i) (t i)).2 fun _ h => N_inj l hn le le_rfl h.1]
  refine ((d.map _).dim_mono (d'.inf_range fun i => Res.map (t i) (f i)) ?_).trans ?_
  · rintro _ ⟨_, ⟨h, y, rfl⟩, rfl⟩
    exact ⟨(N_down l hn le le_rfl).le ⟨_, h, rfl⟩, φ.hom (fun i => Res.down R M' (n i) (t i)) y,
      by simp only [hom_hom, Res.down_comp_map]⟩
  have e := d'.dim_map fun i => QuotientAddGroup.mk' (Res.map (t i) (f i)).range
  rw [← range_hom, dim_N l s.modulus le_rfl s] at e
  have := (s.card_res M).le ((hasSize_index l s.modulus fun i => QuotientAddGroup.mk' (Res.map (t i) (f i)).range).mul
    (s.card_res M')) <| .of_forall fun i => by
      rw [QuotientAddGroup.ker_mk', ← (Res.map (t i) (f i)).range.index_mul_card]
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective _ (Res.map (t i) (f i)).rangeRestrict_surjective)
  linarith

theorem denom (s : I.PowSize R e τ) (h : ∀ x ∈ φ.ball Y τ, φ.proj e (φ.act f x) = 0) :
    ∃ (d : I → ℕ) (g : I → M →ₗ[R] M'), I.PowSize R d 0 ∧ ∀ i, (Adic.L R : ℤ) ^ d i • f i = (Adic.L R : ℤ) ^ e i • g i := by
  classical
  have k := hasSize_index l s.modulus fun i => Res.map (e i) (f i)
  rw [← map_proj l s.modulus le_rfl s, le_bot_iff.1 (_ : AddSubgroup.map _ _ ≤ ⊥), HasDim.dim_bot] at k
  swap
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (proj_act ..).symm.trans (h x hx)
  obtain ⟨d, ν, sd, le, dv⟩ := HasSize.exists_dvd_pow R (m := fun i => (Res.map (e i) (f i)).ker.index) (k.cast (by simp) rfl)
  obtain rfl : ν = 0 := le_antisymm (by simpa using le) sd.pow_nonneg
  have mem : ∀ᶠ i in I.𝒰, (Adic.L R : R) ^ d i • f i ∈ mults R _ (e i) := dv.mono fun i ⟨c, hc⟩ => by
    rw [hc, mul_comm, mul_smul]
    refine Submodule.smul_mem _ c (mem_mults_linearMap.2 fun x => (Submodule.Quotient.mk_eq_zero _).1 ?_)
    simpa [Nat.cast_smul_eq_nsmul] using AddMonoidHom.mem_ker.1 ((Res.map (e i) (f i)).ker.nsmul_index_mem (Res.mk R _ x))
  let d' i := if (Adic.L R : R) ^ d i • f i ∈ mults R _ (e i) then d i else e i
  have (i : I) : ∃ g : M →ₗ[R] M', (Adic.L R : R) ^ e i • g = (Adic.L R : R) ^ d' i • f i := by
    unfold d'; split_ifs with h
    exacts [h, ⟨_, rfl⟩]
  choose g hg using this
  exact ⟨d', g, sd.congr (mem.mono fun i h => by simp [d', h]), fun i => by simp [← Int.cast_smul_eq_zsmul R, hg]⟩

theorem null (pos : 0 < τ) (h : ∀ x ∈ φ.ball Y τ, φ.act f x = 0) : I.Null R f := fun n hn => by
  obtain ⟨ν, s⟩ := hn.exists_powSize R
  obtain ⟨t, st⟩ := I.exists_powSize R pos.le
  obtain ⟨d, g, sd, e⟩ := denom l (f := f) (s.pow_add st) fun x hx => by
    rw [span l (B := (φ.act f).ker) pos (le_add_of_nonneg_left s.pow_nonneg)
      (fun m _ y hy => by simp [act_smul, h y hy]) hx, map_zero]
  filter_upwards [sd.lt st pos] with i lt
  replace lt := (pow_lt_pow_iff_right₀ (Adic.one_lt_real R)).1 lt
  refine mem_mults_linearMap.2 fun x => mults_antitone (by omega : n i ≤ n i + t i - d i) (pow_smul_mem_mults.1 ⟨g i x, ?_⟩)
  simpa [← Int.cast_smul_eq_zsmul R] using congr($((e i).symm) x)

theorem closed (c : φ.Closed Y f) : ∃ a, ∀ {n t ν τ}, I.PowSize R n ν → t ≤ n → I.PowSize R t τ → τ + a ≤ ν →
    (φ.ball Y τ ⊓ (φ.act f).ker).map (φ.proj n) = 𝐍 Y n t ⊓ (φ.hom fun i => Res.map (n i) (f i)).ker := by
  obtain ⟨P, _, _, _, _, Z, g, a, l', hg, ⟨h, e⟩, h', m, b, s, e'⟩ := c
  refine ⟨a, fun {n t ν τ} sn le st big => ?_⟩
  rw [← map_proj l sn.modulus le st]
  ext z; constructor
  · rintro ⟨x, ⟨hx, k⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, AddMonoidHom.mem_ker.2 (by rw [← proj_act, AddMonoidHom.mem_ker.1 k, map_zero])⟩
  · rintro ⟨⟨x, hx, rfl⟩, k⟩
    have z : φ.act g x = 0 := eq_zero l' sn ((bdd_iff l l').1 hg τ x hx) big <| by
      rw [act_congr_null e, ← act_act, proj_act, proj_act, AddMonoidHom.mem_ker.1 k, map_zero]
    exact ⟨x, ⟨hx, smul_eq_zero s (by rw [← act_zsmul, act_congr_null e', ← act_act, z, map_zero])⟩, rfl⟩

theorem balls : φ.Balls Y where
  mono := ball_mono l
  nonpos := nonpos l
  inside τ := ⟨l, ⟨τ, le_rfl⟩, fun _ hn => def_proj l hn τ⟩
  map_proj := map_proj l
  div := div l
  hdim := hdim_ball_eq_finrank_mul l
  dim_range f := dim_range l f
  span := span l
  divide s h := (split' l s _).1 _ h
  cancel := cancel l
  le_of_forall := le_of_forall l
  denom := denom l
  null := null l
  closed := closed l

theorem slide_ball (l' : φ.IsLattice Y') (sn : I.PowSize R n ν) (pos : 0 < τ) (lt : τ + a < ν)
    (h : ∀ x ∈ φ.ball Y τ, φ.proj n (φ.act f x) ∈ (φ.ball Y' (τ + a)).map (φ.proj n)) (σ : ℝ) :
    ∀ x ∈ φ.ball Y σ, φ.proj n (φ.act f x) ∈ (φ.ball Y' (σ + a)).map (φ.proj n) := by
  have up (σ) (le : τ ≤ σ) : ∀ x ∈ φ.ball Y σ, φ.proj n (φ.act f x) ∈ (φ.ball Y' (σ + a)).map (φ.proj n) :=
    span l (B := ((φ.ball Y' (σ + a)).map (φ.proj n)).comap ((φ.proj n).comp (φ.act f))) pos le fun m s x hx =>
      let ⟨y, hy, e⟩ := h x hx
      ⟨m • y, smul_mem l' s hy (by linarith), by simp only [AddMonoidHom.comp_apply, act_smul, proj_smul, e]⟩
  obtain ⟨k, hk⟩ := Archimedean.arch (τ - σ) (sub_pos.2 lt)
  induction k generalizing σ with
  | zero => exact up σ (by simpa using hk)
  | succ k ih =>
    rcases le_total τ σ with le | le
    · exact up σ le
    obtain ⟨b, b0, b1, b2, b3⟩ : ∃ b, 0 ≤ b ∧ b ≤ τ - σ ∧ b ≤ ν - (τ + a) ∧ τ - (σ + b) ≤ k • (ν - (τ + a)) :=
      have := nsmul_nonneg (sub_pos.2 lt).le k
      ⟨min (τ - σ) (ν - (τ + a)), by rw [succ_nsmul] at hk; grind⟩
    obtain ⟨e, s⟩ := I.exists_powSize R b0
    have s := s.intSize_pow
    intro x hx
    obtain ⟨y, hy, ey⟩ := ih _ b3 x (ball_mono l (by linarith) hx)
    obtain ⟨z, hz, ez⟩ := ih _ b3 _ (smul_mem l s.int_sizeLE hx le_rfl)
    have := eq_zero l' sn (sub_mem (smul_mem l' s.int_sizeLE hy (τ' := ν) (by linarith)) (ball_mono l' (by linarith) hz)) le_rfl
      (by rw [map_sub, ez, act_smul, proj_smul, proj_smul, ey, sub_self])
    exact ⟨y, cancel l' s hy (sub_eq_zero.1 this ▸ ball_mono l' (by linarith) hz), ey⟩

theorem mor_iff_ball (l' : φ.IsLattice Y') (hn : I.Modulus n) (le : t ≤ n) (le' : t' ≤ n) (s : I.PowSize R t τ)
    (s' : I.PowSize R t' τ') :
    φ.Mor (fun i => Y i (n i) (t i)) (fun i => Y' i (n i) (t' i)) (fun i => Res.map (n i) (f i)) ↔
      ∀ x ∈ φ.ball Y τ, φ.proj n (φ.act f x) ∈ (φ.ball Y' τ').map (φ.proj n) := by
  rw [(l.box n t hn le).mor_iff (l'.box n t' hn le').toState, ← map_proj l hn le s, ← map_proj l' hn le' s']
  simp only [proj_act]
  exact Set.forall_mem_image

theorem slide (l' : φ.IsLattice Y') {s s' : I → ℕ} {σ σ' : ℝ} {f : ∀ i, Res R M (n i) →+ Res R M' (n i)}
    (sn : I.PowSize R n ν) (a₁ : t ≤ n) (a₂ : t' ≤ n) (b₁ : I.PowSize R t τ) (b₂ : I.PowSize R t' τ') (a₃ : s ≤ n) (a₄ : s' ≤ n)
    (b₃ : I.PowSize R s σ) (b₄ : I.PowSize R s' σ') (pos : 0 < τ) (lt : τ' < ν) (le : τ' - τ ≤ σ' - σ)
    (h : φ.Mor (fun i => Y i (n i) (t i)) (fun i => Y' i (n i) (t' i)) f) :
    φ.Mor (fun i => Y i (n i) (s i)) (fun i => Y' i (n i) (s' i)) f := by
  choose g hg using fun i => Res.exists_map (f i)
  obtain rfl := funext hg
  rw [mor_iff_ball l l' sn.modulus a₁ a₂ b₁ b₂, ← add_sub_cancel τ τ'] at h
  exact (mor_iff_ball l l' sn.modulus a₃ a₄ b₃ b₄).2 fun x hx =>
    AddSubgroup.map_mono (ball_mono l' (by linarith)) (slide_ball l l' sn pos (by linarith) h σ x hx)

end
end ShtukaTheory.CompatibleMorphismClassesNoise
