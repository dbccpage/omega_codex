import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SymmetricTower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SymmetryExtension
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionRatio
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Geometry
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Volumes

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Powers Powers.Vol
open Grand.Volume (Exact vol Apt Rep single Monos)
open Grand.Variety (late familyProduct tens excess Term ev od Consts Serves Adjoins)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {φ : Powers.Flow k} {J E V σ : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor}
  [AddCommGroup E] [Module ℚ E] [AddCommGroup V] [Module ℚ V] [Fintype σ] {D d : ℕ}
local notation "K" => Op k.lin
variable (𝓚 : Compositum 𝓕 φ) {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) (e : 𝓢.D = D) (f : E →+ ∀ j, (𝓕 j).E)

section
variable {G : Type} [OpField G] [Consts (Op k.lin) G] [Consts (Op Ω) G] [Serves (Op k.lin) G] {x : AddChar E G} (scalar : ∀ (g : Laurent.Sym) ψ, g • x ψ = x ψ)
  (adjoins : Adjoins (Op k.lin) (Op Ω) x)

def covering (𝔏 : Ultrafilter (Term (Op Ω) ℕ)) (lim : Tendsto Term.n 𝔏.toFilter late) (reads : ∀ (M : ℕ → Finset (Op Ω)) {Λ : ℝ}, 0 < Λ →
    Tendsto (fun j => excess K (j.κ * Λ) (tens (M j.n : Set (Op Ω)) j.P) ∅) 𝔏.toFilter (𝓝 (𝓢.counter.tail M Λ))) : Covering (Vol.comap (𝓚.monos 𝓢) f) ((𝓚.numbers 𝓢 e).comap f) :=
  ⟨fun p w => vol_comap _ f p ▸ 𝓚.hasMult 𝓢 e (p.comp f) ((fills_comap p).1 w), fun p => ((𝓚.filled 𝓢 e).fill (p.comp f)).imp fun _ h => (fills_comap p).2 h.1,
    𝔏, lim, reads, 𝓚.units f, 𝓚.mono_units 𝓢 f, by simp [Compositum.units], G, x, adjoins.tower, scalar, adjoins.free⟩

theorem exists_covering (dim : 0 < D) : ∃ 𝔏 lim reads, ∃ τ : (covering 𝓚 𝓢 e f scalar adjoins 𝔏 lim reads).Sizes, τ.Tiny = 𝓚.smallness.TinySet := by
  classical
  have S := 𝓚.sized 𝓢 (𝓚.isRow R)
  obtain ⟨𝔏, -, reads, base⟩ := 𝓢.exists_terms fun Λ p => by
    simpa [Volume.vol, dim.ne', p.le, p.ne'] using 𝓚.hasMult 𝓢 e .zero (by simpa using Monos.Fills.one) Λ p
  have lim : Tendsto Term.n 𝔏.toFilter late := fun S m => base (fun n _ => n ∈ S) fun _ _ _ _ _ => m
  let c := covering 𝓚 𝓢 e f scalar adjoins 𝔏 lim reads
  have tiny {δ} (p : 0 < δ) := 𝓢.eventually_tiny S.ruler p
  refine ⟨𝔏, lim, reads, ⟨𝓚.smallness.TinySet, Smallness.TinySet.finite, fun g t l => (t.copy g).subset l, Smallness.TinySet.tens, fun W Λ ε p q => ?_, fun {s δ} fin m p => ?_,
    fun h => base _ fun Y Z r o neg => ?_, fun {H} p z => ?_⟩, rfl⟩
  · obtain ⟨δ, z, h⟩ := 𝓢.exists_tiny ((Vol.tendsto_small.1 tendsto_id).2 W Λ p ε q)
    refine ⟨δ, z, fun Z t => ?_⟩
    refine le_trans (𝓢.counter.tail_le_of_le p fun n => Finset.coe_subset.1 ?_) (h (1 ⊔ Z) le_sup_left
      (t.mono fun n ⟨X, A, r, o, s, t⟩ => ⟨X, A, r, o, Finset.coe_subset.2 (Finset.union_subset (Finset.one_subset.2 o) s), t⟩))
    simp only [Pi.sup_apply, Finset.sup_eq_union, Finset.coe_union, Variety.coe_familyProduct, id, Variety.union_tens, subset_rfl]
  · suffices ∃ Z : ℕ → ℕ → Finset (Op Ω), Tendsto Z late 𝓢.counter.small ∧ ∀ m n, ∀ p ∈ s, ev (c.u p.1 n) * od (p.2 m) ∈ Z m n from
      let ⟨Z, lim, l⟩ := this; (lim.eventually (tiny p)).mono fun m h => h.mono fun n => .subset (Set.image_subset_iff.2 (l m n))
    induction s, fin using Set.Finite.induction_on with
    | empty => exact ⟨_, small_one, by simp⟩
    | @insert p s _ _ ih =>
      obtain ⟨Z, lim, l⟩ := ih fun _ i => m _ (.inr i)
      have u := Variety.mono_move (c.mono p.1) TestsBoundedBy.even
      have v := Variety.mono_move (m p (.inl rfl)) TestsBoundedBy.odd
      have one := Vol.Agree.trans (add_neg_cancel p.1 ▸ (Vol.comap (𝓚.monos 𝓢) f).mul u v : (Vol.comap (𝓚.monos 𝓢) f).Mono 0 _) (.symm (Vol.comap (𝓚.monos 𝓢) f).one)
      obtain ⟨b, null, eq⟩ := ((Vol.Agree.trans v (.symm v)).3.mul_left fun _ n => ev (c.u p.1 n)).trans one.2
      obtain rfl := (one_mul b).symm.trans eq
      exact ⟨_, small_sup null.2 lim, fun i n => Set.forall_mem_insert.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)),
        fun p m => Finset.mem_union_right _ (l i n p m)⟩⟩
  · have lim := 𝓢.tendsto_small (l := pure ()) (fun _ => r) (fun _ => o) neg
    exact h Z (Monos.Fills.one.1.of_sub (.of_small (lim.frequently (.of_forall fun _ => ⟨1, .one, .of_le (by simp)⟩)))) fun δ p => lim.eventually (tiny p)
  · obtain ⟨X, x⟩ := S.exists_fills (p.comp f) fun _ => z _
    choose W r o w using fun m : ℕ => x (m + 1)⁻¹ (by positivity)
    refine ⟨W, fun m => (fills_comap (p.smul (by positivity))).2 ?_, fun δ q => (S.tendsto_small (t := fun m => (m + 1)⁻¹)
      (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)) (p.comp f) o fun m => (w m).1).eventually (tiny q)⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact (Volume.points_smul (t := (m + 1)⁻¹) (by positivity) fun G => H (G.comp f)).symm ▸ w m
end

variable (k φ σ d) in
structure Model {𝔾 : Type} [Group 𝔾] (ρ : 𝔾 → Op Ω → Op Ω) (τ : 𝔾 → V → V) where
  X : Polarised (Op k.lin) σ d
  [consts : Consts (Op Ω) X.F]
  [acts : X.Acts 𝔾]
  x : AddChar V X.F
  cone : IsCone (Op k.lin) (Op Ω) x
  scalar (v : V) : IsScalar (x v)
  adjoins : Adjoins (Op k.lin) (Op Ω) x
  hom_emb (g : 𝔾) (a : Op Ω) : acts.hom g (Variety.emb _ X.F a) = Variety.emb _ X.F (ρ g a)
  hom_x (g : 𝔾) (v : V) : acts.hom g (x v) = x (τ g v)
  root : {c : ℚ // 0 < c} → X.F →ₒ X.F
  root_emb (c : {c : ℚ // 0 < c}) (a : Op Ω) : root c (Variety.emb _ X.F a) = Variety.emb _ X.F (OpHom.ofFEmb (φ.emb (c.1⁻¹ : ℚ)) a)
  root_x (c : {c : ℚ // 0 < c}) (v : V) : root c (x v) = x (c.1⁻¹ • v)
  root_above (c : {c : ℚ // 0 < c}) : ∃ h : IsAuto (Op k.lin) (root c), X.tower.Above (X.tower.map h c.2)
  pad (t : σ → ℚ) : ∀ᶠ i in late, X.tower.pad t i ⊆ Set.range x * Set.range (Variety.emb (Op Ω) X.F)
attribute [instance] Model.consts Model.acts

theorem Model.root_mem [NeZero d] [Nonempty σ] {𝔾 : Type} [Group 𝔾] {ρ} {τ : 𝔾 → V → V} (M : Model k φ σ d ρ τ) (c : {c : ℚ // 0 < c}) {s a} (m : s ∈ M.X.tower.𝒜 (c.1 • a)) :
    UltraPower.map late (M.root c) s ∈ M.X.tower.𝒜 a := termwise_const (M.root c) s ▸ Tower.termwise_mem (fun _ => (M.root_above c).2) m

def narrowOf {G : Type} [OpField G] [Consts (Op Ω) G] (x : E → G) (δ : ℝ) (N : Set G) : Prop := ∃ (g : Laurent.Sym) (t : Set (E × Op Ω)), t.Finite ∧
  (g • ·) '' N ⊆ (fun p => x p.1 * Variety.emb _ G p.2) '' t ∧ ∀ᶠ n in late, 𝓚.smallness.TinySet δ ((fun p => ev (𝓚.units f p.1 n) * od p.2) '' t)

theorem tinySet_flow {δ t : ℝ} {N} (p : 0 < t) : 𝓚.smallness.TinySet δ N → 𝓚.smallness.TinySet (max t 1 * δ) (OpHom.ofFEmb (φ.emb t) '' N)
  | ⟨_, _, r, o, s, h⟩ => ⟨_, _, rep_emb (φ.emb_mem p) r, Finset.mem_image.2 ⟨1, o, map_one _⟩, by simpa only [Finset.coe_image] using Set.image_mono s, 𝓚.smallness.flow h p⟩

theorem eventually_tinySet_flow (j) (a : Op (𝓕 j).F) {δ : ℝ} (p : 0 < δ) : ∀ᶠ t in 𝓝[>] 0, 𝓚.smallness.TinySet δ {OpHom.ofFEmb (φ.emb t) (𝓚.op j a)} := by
  obtain ⟨X, r⟩ := Volume.exists_sys (𝓕 j).k {1, a}
  have o := r.over (Finset.mem_insert_self 1 _)
  filter_upwards [eventually_mem_nhdsWithin, Sizes.eventually_tilt_flow (𝓕 j).stable.scales o p] with t (z : 0 < t) h
  refine ⟨_, _, rep_emb (φ.emb_mem z) (rep_emb (𝓚.const j) r), by simp, by simp [Compositum.op], ?_⟩
  have := (𝓚.small_emb j (X := fun _ => (𝓕 j).φ.flow t X) (.of_forall fun _ => ⟨(𝓕 j).φ.over_flow _ o, h⟩)).exists.choose_spec
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simpa only [Scaling.flow_sys, sysMap_sys, 𝓚.flow j z] using this

theorem flow_cancel {s t : ℝ} (p : 0 < s) (e : s * t = 1) (a : Op Ω) : OpHom.ofFEmb (φ.emb s) (OpHom.ofFEmb (φ.emb t) a) = a :=
  Op.graph_inj.1 (by rw [graph_ofFEmb, graph_ofFEmb, ← φ.emb_mul p (by nlinarith), e, φ.emb_one])

set_option maxHeartbeats 800000 in
theorem exists_model [Algebra ℚ (Op Ω)] [Countable V] [NeZero d] [Nonempty σ] {𝔾 : Type} [Group 𝔾] [Countable 𝔾] {A : ∀ j, Set (Op (𝓕 j).F)} (count : ∀ j, (A j).Countable)
    (dim : 0 < D) (H : Polar σ d ((𝓚.numbers 𝓢 e).comap f)) (ρ : 𝔾 → Op Ω →ₒ Op Ω)
    (τ : 𝔾 →* AddMonoid.End V) (one : ∀ a, ρ 1 a = a) (mul : ∀ g h a, ρ (g * h) a = ρ g (ρ h a)) (const : ∀ g a, ρ g (Variety.emb K _ a) = Variety.emb K _ a)
    (tiny : ∀ g, ∀ δ > 0, ∃ η > 0, ∀ N, 𝓚.smallness.TinySet η N → 𝓚.smallness.TinySet δ (ρ g '' N)) {i : E →+ V} (inj : Function.Injective i)
    (units : ∀ g ψ, ∃ χ, τ g (i ψ) = i χ ∧ (𝓚.monos 𝓢).Mono (f χ) (ρ g ∘ 𝓚.unit (f ψ))) (θ : (σ → ℚ) →+ V) {S : (σ → ℚ) → Set V}
    (eq : ∀ a, (θ a + i ·) '' {ψ | 0 ≤ a ∧ ∃ n, ψ ∈ points (H.body n a)} = S a) (perm : ∀ g a, Set.MapsTo (τ g) (S a) (S a)) :
    ∃ M : Model k φ σ d (ρ ·) (τ ·), M.X.tower.v = H.v ∧ M.X.tower.IsToric H (M.x.compAddMonoidHom i) ∧
      M.X.tower.IsMade H (M.x.compAddMonoidHom i) (narrowOf 𝓚 f fun ψ => M.x (i ψ)) (.range M.acts.hom) ∧ (∀ a, M.X.tower.scalars a = M.x '' S a) ∧
      (∀ j, ∀ a ∈ A j, ∀ ε > 0, ∃ t, Pos t ∧ M.X.tower.IsRatio t ε (Variety.emb _ M.X.F (𝓚.op j a))) ∧
      ∀ ψ, M.X.tower.Terms late 0 fun n => {M.x (-i ψ) * Variety.emb _ M.X.F (𝓚.units f ψ n)} := by
  have := inj.countable
  obtain ⟨C⟩ := nonempty_cone K (Op Ω) V
  have cancel (g v) : τ g⁻¹ (τ g v) = v := DFunLike.congr_fun (map_mul_eq_one τ (inv_mul_cancel g)) v
  choose γ he hx using fun g => C.out.extend (ρ g) (ρ g⁻¹).toRingHom (τ g) (fun a => (mul ..).symm.trans (by rw [inv_mul_cancel, one])) (Function.LeftInverse.injective (cancel g))
  replace hx (g v) : γ g (C.x v) = C.x (τ g v) := hx g v
  have one' : γ 1 = .id _ := C.out.ext (fun a => by rw [he, one]; rfl) fun v => by rw [hx, map_one]; rfl
  have mul' (g h) : γ (g * h) = (γ g).comp (γ h) := C.out.ext (fun a => show _ = γ g (γ h _) by simp only [he, mul]) fun v => show _ = γ g (γ h _) by simp only [hx, map_mul]; rfl
  have fix (g a) : γ g (Variety.emb K C.G a) = Variety.emb K C.G a := by rw [← C.out.adjoins.tower, he, const]
  have auto (g) : IsAuto K (γ g) := ⟨⟨.id _, fix g⟩, (γ g⁻¹).toRingHom, .id _, fix _,
    fun s => DFunLike.congr_fun (show (γ g⁻¹).comp (γ g) = .id _ by rw [← mul', inv_mul_cancel, one']) s⟩
  obtain ⟨𝔏, lim, reads, sizes, small⟩ := exists_covering 𝓚 𝓢 e f (x := C.x.compAddMonoidHom i) (fun g _ => (C.out.scalar _).2 g) (adjoins_comp C.out.adjoins inj) dim
  have z (c : {c : ℚ // 0 < c}) : (0 : ℝ) < c.1 := Rat.cast_pos.2 c.2
  have z' (c : {c : ℚ // 0 < c}) : (0 : ℝ) < (c.1⁻¹ : ℚ) := Rat.cast_pos.2 (inv_pos.2 c.2)
  choose root re rx using fun c : {c : ℚ // 0 < c} => C.out.extend (.ofFEmb (φ.emb (c.1⁻¹ : ℚ))) (OpHom.ofFEmb (φ.emb c.1)).toRingHom (DistribSMul.toAddMonoidHom V c.1⁻¹)
    (flow_cancel (z c) (by simp [c.2.ne'])) (smul_right_injective V (inv_ne_zero c.2.ne'))
  replace rx (c v) : root c (C.x v) = C.x (c.1⁻¹ • v) := rx c v
  have auto' (c) : IsAuto K (root c) := by
    have both (c) : ∃ ψ : K →+* K, ∀ a, root c (Variety.emb K C.G a) = Variety.emb K C.G (ψ a) :=
      (exists_constHom (φ.emb_mem (z' c))).imp fun ψ e a => by rw [← C.out.adjoins.tower, re, e, C.out.adjoins.tower]
    exact ⟨both c, (root ⟨_, inv_pos.2 c.2⟩).toRingHom, (both _).imp fun _ h => ⟨h, fun s => DFunLike.congr_fun (show (root ⟨_, inv_pos.2 c.2⟩).comp (root c) = .id _ from
      C.out.ext (fun a => show root _ (root c _) = Variety.emb _ _ a by rw [re, re, flow_cancel (z' _) (by simp [c.2.ne'])])
        fun v => show root _ (root c _) = C.x v by rw [rx, rx, inv_smul_smul₀ (inv_ne_zero c.2.ne')]) s⟩⟩
  have scale {c : ℚ} (p : 0 < c) (a) : Set.MapsTo (c • ·) (S a) (S (c • a)) := by
    rw [← eq, ← eq]; rintro _ ⟨ψ, ⟨z, n, m⟩, rfl⟩
    exact ⟨c • ψ, ⟨smul_nonneg p.le z, n, by rw [H.body_smul, Volume.points_smul p]; exact Set.smul_mem_smul_set m⟩, by simp only [map_rat_smul θ, map_rat_smul i, smul_add]⟩
  have := fun j => (count j).to_subtype
  obtain ⟨X, v, scalars, above, pad, toric, made, terms⟩ := sizes.exists_tower H (Θ := C.x.compAddMonoidHom θ) (fun _ => C.out.scalar _) (S := (C.x '' S ·)) (γ := Sum.elim γ root) (r := Sum.elim (fun _ => 1) (↑))
    (N := Sum.elim (fun ψ n => {C.x (i (-ψ)) * Variety.emb _ C.G (𝓚.units f ψ n)})
      fun (a : Σ j, A j) n => {Variety.emb _ C.G (OpHom.ofFEmb (φ.emb ((n + 1)⁻¹ : ℚ)) (𝓚.op a.1 a.2))})
    (thin := Sum.forall.2 ⟨fun ψ _ => sizes.narrow_quot ψ, fun a δ p => Nat.hyperfilter_le_atTop <| ((Variety.tendsto_inv_nat.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_tinySet_flow 𝓚 a.1 a.2 p)).mono fun n h => sizes.narrow_emb (by simpa [small] using h)⟩)
    (fun a => by rw [← eq]; exact .trans (Set.image_congr fun ψ _ => (C.x.map_add_eq_mul (θ a) (i ψ)).symm) (Set.image_image C.x ..).symm) (Sum.rec auto auto') (Sum.rec (fun _ => one_pos) (·.2))
    (Sum.forall.2 ⟨fun g => by
      choose χ a b using units g
      refine ⟨ρ g, fun ψ => -χ (-ψ), he g, fun ψ => (hx g (i ψ)).trans (congrArg C.x (show _ = i (-χ (-ψ)) by rw [map_neg, ← a]; simp)), fun ψ => ?_, small ▸ tiny g⟩
      change (𝓚.monos 𝓢).Mono (f (- -χ (-ψ))) (ρ g ∘ 𝓚.units f (-ψ))
      rw [neg_neg]; generalize -ψ = ψ
      obtain rfl | n := eq_or_ne ψ 0
      · rw [show χ 0 = 0 from inj (by simp [← a]), map_zero]; convert (𝓚.monos 𝓢).one; ext1; simp [Compositum.units]
      · simpa [Compositum.units, n] using b ψ,
    fun c => ⟨_, (c.1⁻¹ • ·), re c, fun ψ => (rx c (i ψ)).trans (congrArg C.x (map_rat_smul i ..).symm), fun ψ => by
      change (𝓚.monos 𝓢).Mono (f (-(c.1⁻¹ • ψ))) (OpHom.ofFEmb (φ.emb (c.1⁻¹ : ℚ)) ∘ 𝓚.units f (-ψ))
      rw [← smul_neg, map_rat_smul f]; generalize -ψ = ψ
      obtain rfl | n := eq_or_ne ψ 0
      · rw [map_zero, smul_zero]; convert (𝓚.monos 𝓢).one; ext1; simp [Compositum.units]
      rw [show 𝓚.units f ψ = 𝓚.unit (f ψ) from dite_eq_right n, Compositum.unit, 𝓚.flow_word (z' c)]
      exact 𝓚.mono_word 𝓢 fun j => ⟨_, ((𝓕 j).isUnits.agrees_rep (f ψ j)).flow (𝓕 j).stable (inv_pos.2 c.2), funext fun n => by simp only [Function.comp, Volume.ofMap_hom]⟩,
      small ▸ fun δ p => (exists_pos_mul_lt p (max ((c.1⁻¹ : ℚ) : ℝ) 1)).imp fun η h => ⟨h.1, fun _ k => (tinySet_flow 𝓚 (z' c) k).mono h.2.le⟩⟩⟩) <|
    Sum.forall.2 ⟨fun g a _ => by
      change γ g '' (C.x '' S ((1 : ℚ) • a)) = C.x '' S a
      rw [one_smul, Set.image_comm (hx g), (perm g a).image_subset.antisymm fun v m => ⟨_, perm g⁻¹ a m, by simpa using cancel g⁻¹ v⟩], fun c a _ => by
      change root c '' (C.x '' S (c.1 • a)) = C.x '' S a
      have := (scale (inv_pos.2 c.2) (c.1 • a)).image_subset
      rw [inv_smul_smul₀ c.2.ne'] at this
      rw [Set.image_comm (rx c), this.antisymm fun v m => ⟨_, scale c.2 a m, inv_smul_smul₀ c.2.ne' v⟩]⟩
  let M : Model k φ σ d (ρ ·) (τ ·) := {
    X := { F := C.G, field := C.field, consts := C.consts, serves := C.serves, tower := X }
    consts := C.consts'
    acts := ⟨γ, fun s => DFunLike.congr_fun one' s, fun g h s => DFunLike.congr_fun (mul' g h) s, fix, fun g _ => above (.inl g)⟩
    root := root, root_emb := re, root_x := rx, root_above := fun c => ⟨auto' c, above (.inr c)⟩
    x := C.x, cone := C.out, scalar := C.out.scalar, adjoins := C.out.adjoins, hom_emb := he, hom_x := hx
    pad := fun t => (pad t).mono fun _ h => h.trans (Set.mul_subset_mul_right (by rintro _ ⟨ψ, rfl⟩; exact ⟨_, C.x.map_add_eq_mul (θ t) (i ψ)⟩)) }
  refine ⟨M, v, toric, by unfold narrowOf; rw [← small]; exact made _ (Set.range_subset_iff.2 fun g => ⟨.inl g, rfl⟩),
    congrFun scalars, fun j a m ε p => ?_, fun ψ => by rw [← map_neg]; exact terms (.inl ψ)⟩
  obtain ⟨n, h⟩ := (Tower.Terms.isRatio (X := M.X.tower) (t := 1) (terms (.inr ⟨j, a, m⟩)) (fun _ => one_pos) p).exists
  have q : (0 : ℚ) < n + 1 := by positivity
  replace h := h.map (t' := (n + 1 : ℚ) • real 1) fun s m => M.root_mem ⟨_, inv_pos.2 q⟩ (by rwa [inv_smul_smul₀ q.ne'])
  refine ⟨_, fun _ => ?_, (congrArg _ ((re _ _).trans (congrArg _ (flow_cancel (z' _) (by push_cast; field_simp) _)))).mp h⟩
  simp only [Pi.smul_apply, real, Rat.smul_def, Pi.one_apply]; positivity

theorem exists_polar [Countable E] (Y : Numbers E d) {S : Set E} (conv : Convex ℚ S) (zero : 0 ∈ S) {v : ℝ} (pos : 0 < v)
    (lub : IsLUB (vol Y '' {P | IsPolytope P ∧ points P ⊆ S}) v) : ∃ H : Polar Unit d Y, H.v = v ∧ ∀ a ≥ 0, ∀ ψ, (∃ n, ψ ∈ points (H.body n a)) ↔ ψ ∈ a () • S := by
  classical
  obtain ⟨s, rfl⟩ := S.to_countable.exists_eq_range ⟨0, zero⟩
  let T (n) := insert 0 ((Finset.range n).image s)
  let P (n) (G : Val E) := (T n).sup' (Finset.insert_nonempty ..) G
  have le (n) : ∀ ψ ∈ T n, ∀ G : Val E, G ψ ≤ P n G := fun ψ m G => Finset.le_sup' G m
  have top (n) (G : Val E) : ∃ ψ ∈ T n, G ψ = P n G := (Finset.exists_mem_eq_sup' _ G).imp fun _ h => ⟨h.1, h.2.symm⟩
  have poly (n) : IsPolytope (P n) := isPolytope_iff.2 ⟨_, le n, top n⟩
  have mono : Monotone P := fun _ _ l G => Finset.sup'_mono G (Finset.insert_subset_insert 0 (Finset.image_subset_image (Finset.range_mono l))) _
  have sub (n) : points (P n) ⊆ .range s := (Toric.points_eq (le n) (top n)).trans_subset (convexHull_min (by simpa [T, Set.insert_subset_iff] using zero) conv)
  have mem (m) : ∀ᶠ n in atTop, s m ∈ T n := (eventually_gt_atTop m).mono fun n l => Finset.mem_insert_of_mem (Finset.mem_image_of_mem s (by simpa))
  have lim : Tendsto (vol Y <| P ·) atTop (𝓝 v) := tendsto_atTop_isLUB (fun _ _ l => Lower.vol_mono Y (poly _) (poly _) (mono l))
    ⟨Set.forall_mem_range.2 fun n => lub.1 ⟨_, ⟨poly n, sub n⟩, rfl⟩, fun w h => lub.2 <| Set.forall_mem_image.2 fun Q ⟨q, l⟩ => by
      obtain ⟨t, a, b⟩ := isPolytope_iff.1 q
      obtain ⟨n, m⟩ := (t.eventually_all.2 fun ψ m => show ∀ᶠ n in atTop, ψ ∈ T n from let ⟨j, e⟩ := l (a ψ m); e ▸ mem j).exists
      exact (Lower.vol_mono Y q (poly n) fun G => let ⟨ψ, i, e⟩ := b G; e ▸ le n ψ (m ψ i) G).trans (h ⟨n, rfl⟩)⟩
  refine ⟨⟨fun n _ => P n, fun n _ => poly n, fun n _ G => by simpa using le n 0 (by simp [T]) G, fun _ _ l _ => mono l, v, pos, fun {t} _ => by
    simpa [vol_smul Y (poly _), monomial, mul_comm v] using lim.const_mul ((t () : ℝ) ^ d)⟩, rfl, fun a z ψ => ?_⟩
  simp only [Polar.body, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  obtain e | p := (show 0 ≤ a () from z ()).eq_or_lt
  · simp [← e, Set.zero_smul_set ⟨0, zero⟩]
  simp only [Volume.points_smul p]
  exact ⟨fun ⟨n, m⟩ => Set.smul_set_mono (sub n) m, by rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact (mem m).exists.imp fun n i => Set.smul_mem_smul_set (le n _ i)⟩

end FormsAsCovers.Blur.True
