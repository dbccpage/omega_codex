import Gln.GaussianModel.Foundations.Laurent.Dirichlet.OuterFunctions
import Gln.GaussianModel.Foundations.Laurent.Statements
import Gln.GaussianModel.Foundations.Laurent.Transport.Slope
import Gln.GaussianModel.Foundations.CompactLieGroups.MontgomeryZippin

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology Label Ser GaussianFoundations.Lie

variable {F F' : Type} [OpField F] [OpField F'] {φ : F →ₒ F'} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [IsLie G]

variable (G) in
theorem exists_nhds_conjLE_diagSub : ∃ V ∈ 𝓝 (1 : G), ∃ Z : Set (G × G), IsClosed Z ∧ (∀ x g y, g ∈ V → x * g * y ∈ V → (x, y⁻¹) ∈ Z) ∧
    ∀ (Γ : Subgroup (G × G)) g g', (∀ x ∈ Γ, g * x * g' ∈ Z) → ConjLE Γ (diagSub G) := by
  obtain ⟨W, o, s, mz⟩ := montgomery_zippin (isClosed_diagSub (G := G)) univ_mem
  let z (v : G × G) (y : G) := (v.1 * y * v.2⁻¹, y)
  have : ∀ᶠ v in 𝓝 ((1 : G × G), (1 : G × G)), ∀ y ∈ (univ : Set (G × G)), z v.1 y.1 * (z v.2 y.2)⁻¹ ∈ W :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ContinuousAt.eventually_mem (by fun_prop) (o.mem_nhds (s (by simp [z])))
  rw [nhds_prod_eq] at this
  obtain ⟨N, ⟨n, c⟩, w⟩ := (closed_nhds_basis _).prod_self.eventually_iff.1 this
  obtain ⟨V, v, l⟩ := mem_prod_self_iff.1 (nhds_prod_eq (x := (1 : G)) (y := (1 : G)) ▸ n)
  refine ⟨V, v, _, ((c.isCompact.prod isCompact_univ).image (f := fun p => z p.1 p.2) (by fun_prop)).isClosed,
    fun x g y i j => ⟨((x * g * y, g), y⁻¹), ⟨l ⟨j, i⟩, trivial⟩, by simp [z]⟩, fun Γ g g' h => ?_⟩
  obtain ⟨a, -, k⟩ := mz (Γ.map (MulAut.conj g)) <| by
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨p, i, e⟩ := h x m
    obtain ⟨q, j, f⟩ := h 1 (one_mem _)
    simpa [e, f, mul_assoc] using w (x := (p.1, q.1)) ⟨i.1, j.1⟩ (p.2, q.2) trivial
  exact ⟨g⁻¹ * a, fun x m => by simpa [mul_assoc] using k _ ⟨x, m, rfl⟩⟩

variable [Gauss] (𝒟 : Disc F G)

theorem Disc.exists_step : ∃ N, ∀ {F' : Type} [OpField F'] {φ : F →ₒ F'} (p q : Point φ), N < q.n → p.n = q.n + 1 → 𝒟.fibre p ≋ 𝒟.fibre q := by
  have D := 𝒟.one_le
  obtain ⟨V, v, Z, c, band, conj⟩ := exists_nhds_conjLE_diagSub G
  obtain ⟨f, cf, one, pos, big⟩ := exists_weight v (r := 43 * 𝒟.D) (by linarith)
  obtain ⟨a, b, ab⟩ := Frame.exists_two
  obtain ⟨Θ, o, i⟩ := 𝒟.exists_outer (z := b) cf a.fst_apart_snd (by apart)
  obtain ⟨Θ', o', j⟩ := 𝒟.exists_outer (z := (a, Θ)) cf b.fst_apart_snd (by apart)
  obtain ⟨N, x⟩ := exists_eval_notMem (o.plane _) (o.notMem 1)
  obtain ⟨N', x'⟩ := exists_eval_notMem (o'.plane _) (o'.notMem 1)
  refine ⟨N + N', fun {F'} _ φ p q n e => ?_⟩
  have l : q.n < p.n := by omega
  have poles := (𝒟.poles_fibre p).prod (𝒟.poles_fibre q)
  obtain ⟨Γ, h⟩ := ((𝒟.fibre p).prod (𝒟.fibre q)).exists_group
  refine h.iso_iff.2 (by_contra fun no => ?_)
  replace i := i.apply .left
  replace j := apart_prod.1 (ev_apart l (o'.plane .left) (j.apply _))
  refine ((Gauss.out poles).gauss (.id _) (a := a) (b := b) (X := ev p q (Θ .left)) (X' := ev p q (Θ' .left)) h c.isOpen_compl
    (fun g g' => by simpa only [not_forall, exists_prop, mem_compl_iff] using mt (conj Γ g g') no)
    (.prod (apart_prod.2 ⟨ab, j.1.symm⟩) (ev_apart l (o.plane _) (apart_prod.2 ⟨i, j.2.symm.apply _⟩)))
    (x φ (by simpa) (by simp [e]; omega)) (x' φ (by simpa) (by simp [e]; omega))).1 ?_
  rw [Ser.map_id, OpHom.id_apply, mul_assoc, ← one_mul (_ * (_ * ev p q _))]
  refine val_of_local .left fun ⟨x, y⟩ m => ?_
  obtain ⟨A, B, u, w, xa, yb, s⟩ := isOpen_prod_iff.1 c.isOpen_compl x y m
  filter_upwards [eventually_smallSets_subset.2 ((u.prod w).mem_nhds ⟨xa, yb⟩)] with S sub _
  have := ((o.analytic .left).mul (A := A) (A' := B⁻¹) (k := fun _ => 43 * 𝒟.D) o' (by fun_prop) o.frames (by apart) fun x i y j g => by
    have := band x g y; have := s (a := (x, y⁻¹)) ⟨i, j⟩; have := pos g; have := pos (x * g * y)
    obtain n | n : g ∉ V ∨ x * g * y ∉ V := by tauto
    all_goals dsimp; linarith [big _ n]).val
  replace := ev_val l (Val₂.mono this (by linarith) le_rfl)
  simp only [Side.left_mul] at this
  rw [ev_mul l (Val₂.plane box_val) (mul_mem (o.plane _) (o'.plane _)), ev_box l, ev_mul l (o.plane _) (o'.plane _),
    ← Cover.inv_apply (Y := 𝒟.fibre q), inv_def, map_apply _ w.inv.measurableSet, inv_preimage, inv_inv,
    ← Commute.pair_apply (Apart.labels (by apart)) u.measurableSet w.measurableSet, ← Link.prod_apply ab] at this
  rw [Side.one_mul]
  refine Val.mono (val_of_subset (s := .left) (poles.val a b S) (u.prod w).measurableSet sub this) ?_
  simp only [one, e, Point.ord_val]; push_cast; nlinarith [q.one_le]

theorem Disc.exists_iso : ∃ N, ∀ {F' : Type} [OpField F'] {φ : F →ₒ F'} (p q : Point φ), N < p.n → N < q.n → 𝒟.fibre p ≋ 𝒟.fibre q := by
  obtain ⟨N, h⟩ := 𝒟.exists_step
  refine ⟨N, fun {F'} _ φ p q i j => ?_⟩
  have (p : Point φ) (l : N < p.n) (n) (k : p.n ≤ n) : 𝒟.fibre ({ c := 1, n := n + 1 } : Point φ) ≋ 𝒟.fibre p := by
    induction n, k using Nat.le_induction with
    | base => exact h _ _ l rfl
    | succ n k i => exact .trans (h _ _ (by dsimp; omega) rfl) i
  exact (this p i (p.n + q.n) (by omega)).symm.trans (this q j _ (by omega))

variable [Residue] {Y : Cover (Ser F) G} (tame : Y.Tame) (strong : Y.StronglyConnected) (centre : Subgroup.center G = ⊥)
include tame strong centre

omit [Gauss] in
theorem exists_disc : ∃ 𝒟 : Disc F G, 𝒟.Y = Y := by
  obtain ⟨D, p⟩ := strong.meromorphic
  obtain ⟨m, i⟩ := (Residue.out strong.meromorphic).boundary tame strong centre
  refine ⟨⟨Y, max 1 D, le_max_left .., p.mono (le_max_right ..), centre, fun {F'} _ φ q => ?_, m, i⟩, rfl⟩
  have s : (Y.image (Ser.map φ)).StronglyConnected := ⟨strong.meromorphic.map φ, fun ψ n z => by
    convert strong.out (ψ.comp φ) z using 1; simp only [Cover.image_image]; congr 1; ext; simp⟩
  simpa [Point.emb] using ((Residue.out s.meromorphic).connected s q.n_ne q.ord_val (.inr ⟨_, rfl⟩)).out (.id _) one_ne_zero

theorem _root_.GaussianFoundations.Laurent.Cover.Tame.exists_iso_expand : ∃ N, ∀ m ≥ N, ∀ n ≥ N, Y.image (expand m) ≋ Y.image (expand n) := by
  obtain ⟨𝒟, rfl⟩ := exists_disc tame strong centre
  obtain ⟨N, h⟩ := 𝒟.exists_iso
  refine ⟨N + 1, fun m i n j => ?_⟩
  simpa [Disc.fibre, Point.emb, Point.val, expand] using h (φ := .id F) ⟨1, m, by simp, by omega⟩ ⟨1, n, by simp, by omega⟩ i j

theorem exists_named_disc_expand : ∃ (𝒟 : Disc F G) (n : ℕ), 𝒟.Y = Y.image (expand (n + 1)) ∧ 𝒟.HasEquivalentFibres := by
  obtain ⟨𝒟, rfl⟩ := exists_disc tame strong centre
  obtain ⟨N, h⟩ := 𝒟.exists_iso
  obtain ⟨ℰ, e⟩ := exists_disc (tame.expand (N + 1))
    ((Residue.out strong.meromorphic).connected strong N.succ_ne_zero (by simp) (.inr ⟨1, by simp⟩)) centre
  refine ⟨ℰ, N, e, ⟨fun {F'} _ φ p q => ?_⟩⟩
  have (p : Point φ) : ℰ.fibre p = 𝒟.fibre (⟨p.c ^ (N + 1), p.n * (N + 1), by simp, by simp⟩ : Point φ) := by
    simp only [Disc.fibre, e, Cover.image_image]; congr 1
    exact hom_ext (by simp) (by simp [Point.val, mul_pow, pow_mul])
  rw [this, this]; exact h _ _ (by dsimp; nlinarith [p.pos]) (by dsimp; nlinarith [q.pos])

end GaussianFoundations.Laurent.Dirichlet
