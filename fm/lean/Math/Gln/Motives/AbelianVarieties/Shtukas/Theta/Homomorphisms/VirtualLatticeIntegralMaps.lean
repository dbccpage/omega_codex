import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
import Gln.Motives.AbelianVarieties.Shtukas.State.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places

noncomputable section
namespace ShtukaTheory.Theta
open Filter Topology MeasureTheory Fibre

variable {I : Index} [ElementFunctorNoiseTheory]

section
variable {S : I → System} {φ : Fibre I S} {R M M' M'' : Type} [CommRing R] [Adic R]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {Y : ∀ i, (S i).Boxes R M} {Y' : ∀ i, (S i).Boxes R M'} {Y'' : ∀ i, (S i).Boxes R M''}
  {f f' : I → M →ₗ[R] M'} {g : I → M' →ₗ[R] M''} {a b : ℝ}

variable (φ Y Y' f a) in
def IsIntegralLatticeMap : Prop := ∀ τ, ∀ x ∈ φ.ball Y τ, φ.act f x ∈ φ.ball Y' (τ + a)

theorem IsIntegralLatticeMap.trans (h : IsIntegralLatticeMap φ Y Y' f a) (k : IsIntegralLatticeMap φ Y' Y'' g b) : IsIntegralLatticeMap φ Y Y'' (fun i => g i ∘ₗ f i) (a + b) := fun τ x m => by
  rw [← act_act, ← add_assoc]; exact k _ _ (h _ _ m)

theorem IsIntegralLatticeMap.post (h : IsIntegralLatticeMap φ Y Y' f a) (k : IsIntegralLatticeMap φ Y' Y'' g 0) : IsIntegralLatticeMap φ Y Y'' (fun i => g i ∘ₗ f i) a := by
  simpa using h.trans k

theorem IsIntegralLatticeMap.pre (k : IsIntegralLatticeMap φ Y' Y'' g a) (h : IsIntegralLatticeMap φ Y Y' f 0) : IsIntegralLatticeMap φ Y Y'' (fun i => g i ∘ₗ f i) a := by
  simpa using h.trans k

theorem IsIntegralLatticeMap.congr (h : IsIntegralLatticeMap φ Y Y' f a) (e : ∀ᶠ i in I.𝒰, f i = f' i) : IsIntegralLatticeMap φ Y Y' f' a := by
  rwa [IsIntegralLatticeMap, ← act_congr e]

theorem IsIntegralLatticeMap.of_eq (h : IsIntegralLatticeMap φ Y Y' f a) (e : ∀ i, f i = f' i) : IsIntegralLatticeMap φ Y Y' f' a := h.congr (.of_forall e)

theorem IsIntegralLatticeMap.sum {κ : Type} [Fintype κ] {f : κ → I → M →ₗ[R] M'} (h : ∀ k, IsIntegralLatticeMap φ Y Y' (f k) a) :
    IsIntegralLatticeMap φ Y Y' (fun i => ∑ k, f k i) a := fun τ x m => by
  rw [act_sum]; exact sum_mem fun k _ => h k _ _ m

variable [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M']

theorem IsIntegralLatticeMap.of (h : φ.Bdd Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') : IsIntegralLatticeMap φ Y Y' f a :=
  (ElementFunctorNoiseTheory.bdd_iff l l').1 h

theorem IsIntegralLatticeMap.bdd (h : IsIntegralLatticeMap φ Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') : φ.Bdd Y Y' f a :=
  (ElementFunctorNoiseTheory.bdd_iff l l').2 h

theorem IsIntegralLatticeMap.int (l : φ.IsLattice Y) {m : I → ℤ} (h : I.SizeLE (fun i => m i) a) : IsIntegralLatticeMap φ Y Y (fun i => m i • .id) a :=
  .of (l.smul m a h) l l

omit [Module.Free R M] [Module.Finite R M] in
theorem IsIntegralLatticeMap.cancel {m : ℤ} (h : IsIntegralLatticeMap φ Y Y' (fun i => m • f i) a) (ne : m ≠ 0) (l : φ.IsLattice Y') : IsIntegralLatticeMap φ Y Y' f a := by
  intro τ x hx
  have s : I.IntSize (fun _ => m) 0 := Index.intSize_const ne
  obtain ⟨y, hy, z, hz, e⟩ := (ElementFunctorNoiseTheory.balls l).divide (τ := τ + a) s ((add_zero (τ + a)).symm ▸ h τ x hx)
  rw [(ElementFunctorNoiseTheory.balls l).nonpos le_rfl, AddSubgroup.mem_bot] at hy
  rw [hy, zero_add, act_zsmul fun _ => m] at e
  have : φ.act f x - z = 0 := ElementFunctorNoiseTheory.eq_zero s (by rw [smul_def, map_sub, ← smul_def, ← smul_def, e, sub_self])
  rwa [sub_eq_zero.1 this]

variable {X X' Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Z i)]

theorem exact_iff_rk [StateTheory] {y : ∀ i, (S i).Flag (X i)} {y' : ∀ i, (S i).Flag (X' i)} (h : φ.State y) (h' : φ.State y')
    {f : ∀ i, X i →+ X' i} {π : ∀ i, X' i →+ Z i} (e : ∀ᶠ i in I.𝒰, (π i).comp (f i) = 0) :
    φ.N y' ⊓ (φ.hom π).ker ≤ (φ.N y).map (φ.hom f) ↔
      φ.rk (fun i => (S i).oplus (y i) (y' i)) (fun i => (f i).coprod (.id _)) ≤ φ.rk y f + φ.rk y' π := by
  have e1 := h.dim_sup_map h' f fun _ => .id _
  rw [show φ.hom (fun i => AddMonoidHom.id (X' i)) = .id _ from AddMonoidHom.ext hom_id, AddSubgroup.map_id] at e1
  have e2 := HasDim.modular (h.def_N.map f) h'.def_N
  have e3 := h'.def_N.dim_map π
  rw [h.dim_map_N] at e2
  rw [h'.dim_map_N] at e3
  have d1 := (h.def_N.map f).inf h'.def_N
  have d2 := h'.def_N.inf_ker π
  refine ⟨fun k => by linarith [d2.dim_mono d1 (le_inf k inf_le_left)], fun k => ?_⟩
  rw [← d1.eq_of_dim_le d2 _ (by linarith)]
  · exact inf_le_left
  · rintro _ ⟨⟨x, -, rfl⟩, m⟩
    exact ⟨m, (hom_hom ..).trans (hom_eq_zero e x)⟩

theorem count_pi [StateTheory] {κ ι : Type} [Fintype κ] [Fintype ι] [Nonempty ι] {n t : I → ℕ} {y : ∀ i, (S i).Flag (X i)}
    (h : φ.State y) (hn : I.Modulus n) (ht : t ≤ n) {x : κ → ι → ∀ i, Res R R (n i) →+ X i}
    (m : ∀ j k, φ.Mor (fun i => (S i).β R (n i) (t i)) y (x j k))
    (inj : ∀ᶠ i in I.𝒰, ∀ b : κ → ℤ, (∀ j, |b j| < (Adic.L R : ℤ) ^ t i) →
      (∀ k, ∑ j, b j • x j k i (Submodule.Quotient.mk 1) = 0) → b = 0) :
    Fintype.card κ * I.lim (fun i => t i * Real.log (Adic.L R) / I.U i) ≤ Fintype.card ι * φ.rk y fun _ => .id _ := by
  have sβ := ((isLattice_β (φ := φ) R).box n t hn ht).toState
  have key (s : Finset ι) (ne : s.Nonempty) : ∃ (Z : I → Type) (_ : ∀ i, AddCommGroup (Z i)) (z : ∀ i, (S i).Flag (Z i))
      (u : κ → ∀ i, Res R R (n i) →+ Z i), φ.State z ∧ φ.rk z (fun _ => .id _) = s.card * φ.rk y (fun _ => .id _) ∧
      (∀ j, φ.Mor (fun i => (S i).β R (n i) (t i)) z (u j)) ∧
      ∀ i (b : κ → ℤ) r, ∑ j, b j • u j i r = 0 → ∀ k ∈ s, ∑ j, b j • x j k i r = 0 := by
    induction ne using Finset.Nonempty.cons_induction with
    | singleton k => exact ⟨X, inferInstance, y, fun j => x j k, h, by simp, fun j => m j k, by simp⟩
    | cons k s _ _ ih =>
      obtain ⟨Z, _, z, u, hz, r, mu, e⟩ := ih
      refine ⟨fun i => X i × Z i, inferInstance, _, fun j i => (x j k i).prod (u j i), h.oplus hz, ?_, fun j => ?_, ?_⟩
      · refine (h.rk_prodMap hz (fun _ => .id _) fun _ => .id _).trans ?_
        rw [r, Finset.card_cons]; push_cast; ring
      · refine (sβ.mor_iff (h.oplus hz)).2 fun w hw => (h.mem_oplus hz).2 ?_
        rw [hom_hom, hom_hom]
        exact ⟨(sβ.mor_iff h).1 (m j k) w hw, (sβ.mor_iff hz).1 (mu j) w hw⟩
      · intro i b r z0
        exact Finset.forall_mem_cons .. |>.2 ⟨by simpa [Prod.fst_sum] using congrArg Prod.fst z0,
          e i b r (by simpa [Prod.snd_sum] using congrArg Prod.snd z0)⟩
  obtain ⟨Z, _, z, u, hz, r, mu, e⟩ := key .univ Finset.univ_nonempty
  have := hz.count (t := fun _ : κ => t) (f := fun _ => .id _) hn (fun _ => ht) mu
    (inj.mono fun i inj b hb z0 => inj b hb fun k => e i b _ z0 k (Finset.mem_univ k))
  simpa [r] using this

end

variable [StateTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} {R M M' M'' : Type} [CommRing R] [Adic R]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {Y : I → W.Boxes R M} {Y' : I → W.Boxes R M'} {f : I → M →ₗ[R] M'} {a : ℝ} {Δ : I → ℝ}

omit [ElementFunctorNoiseTheory] [StateTheory] in
theorem low_of_size [Module.Finite R M] (h : W.LowLattice Y fun _ => 1) (hΔ : I.HasSize Δ 0) : W.LowLattice Y Δ :=
  ⟨h.toIsLattice, fun n t a b => (h.low n t a b).mono hΔ.pos (Index.HasSize.one.div₀ hΔ).sizeLE⟩

omit [ElementFunctorNoiseTheory] [StateTheory] in
theorem nearly_lattice [Module.Finite R M] (h : W.LowLattice Y fun _ => 1) (hΔ : I.HasSize Δ 0) (p : I → ℕ) :
    ∀ᶠ ω in I.nearly fun i => W.above (p i), (W.fibre I ω Δ).IsLattice Y :=
  (HeightedPlaceSystem.load_above p hΔ.pos).isLattice (low_of_size h hΔ)

variable [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M']

omit [StateTheory] in
theorem IsIntegralLatticeMap.generic {φ : W.Fibre I} (h : (W.generic I).Bdd Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') :
    IsIntegralLatticeMap φ Y Y' f a := .of ((W.generic_finer φ).bdd h) l l'

omit [StateTheory] in
theorem bdd_of_infinite (h : W.LowLattice Y fun _ => 1) (h' : W.LowLattice Y' fun _ => 1) (hΔ : I.HasSize Δ 0)
    (k : ∃ᶠ ω in I.nearly fun _ => W.above 0, IsIntegralLatticeMap (W.fibre I ω Δ) Y Y' f a) : (W.generic I).Bdd Y Y' f a :=
  (HeightedPlaceSystem.load_above (fun _ => 0) hΔ.pos).bdd (low_of_size h hΔ) (low_of_size h' hΔ) <|
    (k.and_eventually ((nearly_lattice h hΔ _).and (nearly_lattice h' hΔ _))).mono fun _ ⟨k, l, l'⟩ => k.bdd l l'

theorem exact_transfer (h : W.LowLattice Y fun _ => 1) (h' : W.LowLattice Y' fun _ => 1) (b : (W.generic I).Bdd Y Y' f a)
    {π : I → M' →ₗ[R] M''} (e : ∀ᶠ i in I.𝒰, π i ∘ₗ f i = 0) {c : ℝ} (c0 : 0 ≤ c)
    (inf : ∀ᶠ ω in I.nearly fun _ => W.above 0, ∃ (g : I → M' →ₗ[R] M) (r : I → M'' →ₗ[R] M'),
      IsIntegralLatticeMap (W.fibre I ω fun _ => 1) Y' Y g c ∧ ∀ᶠ i in I.𝒰, f i ∘ₗ g i + r i ∘ₗ π i = .id)
    (hΔ : I.HasSize Δ 0) (p : I → ℕ) : ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ τ, ∀ y ∈ (W.fibre I ω Δ).ball Y' τ,
      (W.fibre I ω Δ).act π y = 0 → ∃ x ∈ (W.fibre I ω Δ).ball Y (τ + (c + 1)), (W.fibre I ω Δ).act f x = y := by
  have key (k : ℕ) : ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ y ∈ (W.fibre I ω Δ).ball Y' k,
      (W.fibre I ω Δ).act π y = 0 → ∃ x ∈ (W.fibre I ω Δ).ball Y (k + c), (W.fibre I ω Δ).act f x = y := by
    have a0 := abs_nonneg a
    obtain ⟨n, hn⟩ := Index.exists_powSize (I := I) (R := R) (ν := k + c + |a|) (by positivity)
    obtain ⟨t, le, ht⟩ := hn.exists_pow_le (τ := k + c) (by positivity) (by linarith)
    obtain ⟨t', le', ht'⟩ := hn.exists_pow_le (τ := k) (by positivity) (by linarith)
    have mn := hn.modulus
    have s := (h.box n t mn le).toState
    have s' := (h'.box n t' mn le').toState
    have e' : ∀ᶠ i in I.𝒰, (Res.map (n i) (π i)).comp (Res.map (n i) (f i)) = 0 :=
      e.mono fun i e => by rw [← Res.map_comp, e, Res.map_zero]
    let P (φ : W.Fibre I) := (φ.N fun i => Y' i (n i) (t' i)) ⊓ (φ.hom fun i => Res.map (n i) (π i)).ker ≤
      (φ.N fun i => Y i (n i) (t i)).map (φ.hom fun i => Res.map (n i) (f i))
    have iff {Δ : I → ℝ} (hΔ : I.HasSize Δ 0) (p : I → ℕ) :
        ∀ᶠ ω in I.nearly fun i => W.above (p i), P (W.fibre I ω Δ) ↔ P (W.generic I) := by
      have l := HeightedPlaceSystem.load_above (W := W) p hΔ.pos
      have w := ((low_of_size h hΔ).low n t mn le).light
      have w' := ((low_of_size h' hΔ).low n t' mn le').light
      filter_upwards [l.rk s w fun i => Res.map (n i) (f i), l.rk s' w' fun i => Res.map (n i) (π i),
        l.rk (s.oplus s') (w.oplus w') fun i => (Res.map (n i) (f i)).coprod (.id _)] with ω r1 r2 r3
      have g := W.generic_finer (W.fibre I ω Δ)
      simp only [P]
      rw [exact_iff_rk s s' e', exact_iff_rk (g.state s) (g.state s') e', r1, r2, r3]
    have gen : P (W.generic I) := by
      obtain ⟨ω, ⟨g, r, hg, split⟩, iff, l, l'⟩ := (inf.and <| (iff .one fun _ => 0).and <|
        (nearly_lattice h .one _).and (nearly_lattice h' .one _)).exists
      refine iff.1 ?_
      simp only [P]
      rw [← (ElementFunctorNoiseTheory.balls l).map_proj mn le ht, ← (ElementFunctorNoiseTheory.balls l').map_proj mn le' ht']
      rintro _ ⟨⟨y, hy, rfl⟩, z⟩
      refine ⟨_, ⟨_, hg _ _ hy, rfl⟩, ?_⟩
      conv_rhs => rw [← act_id y, ← act_congr split, act_add, ← act_act, ← act_act, map_add, proj_act _ r, proj_act _ π,
        AddMonoidHom.mem_ker.1 z, map_zero, add_zero, proj_act]
    filter_upwards [iff hΔ p, nearly_lattice h hΔ p, nearly_lattice h' hΔ p] with ω iff l l' y hy z
    have loc := iff.2 gen
    simp only [P] at loc
    have B := ElementFunctorNoiseTheory.balls l'
    rw [← (ElementFunctorNoiseTheory.balls l).map_proj mn le ht, ← B.map_proj mn le' ht'] at loc
    obtain ⟨_, ⟨x, hx, rfl⟩, q⟩ := loc ⟨⟨y, hy, rfl⟩, AddMonoidHom.mem_ker.2 (by rw [← proj_act, z, map_zero])⟩
    obtain ⟨w, hw, d⟩ := B.div (τ := k + c + |a|) hn
      (sub_mem (B.mono (by linarith [le_abs_self a]) (IsIntegralLatticeMap.generic b l l' _ _ hx)) (B.mono (by linarith) hy))
      (by rw [map_sub, proj_act, q, sub_self])
    rw [B.nonpos (sub_self _).le, AddSubgroup.mem_bot] at hw
    exact ⟨x, hx, sub_eq_zero.1 (by rw [← d, hw, smul_def, map_zero])⟩
  filter_upwards [Index.nearly_forall key, nearly_lattice h hΔ p, nearly_lattice h' hΔ p] with ω key l l' τ y hy z
  rcases le_total τ 0 with t | t
  · rw [(ElementFunctorNoiseTheory.balls l').nonpos t, AddSubgroup.mem_bot] at hy
    exact ⟨0, zero_mem _, by rw [hy, map_zero]⟩
  · obtain ⟨x, hx, e⟩ := key ⌈τ⌉₊ y ((ElementFunctorNoiseTheory.balls l').mono (Nat.le_ceil τ) hy) z
    exact ⟨x, (ElementFunctorNoiseTheory.balls l).mono (by linarith [Nat.ceil_lt_add_one t]) hx, e⟩

end ShtukaTheory.Theta
