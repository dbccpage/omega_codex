import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.GroundRingLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.SharpFreeModules

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open Diagonal.PartialClassEmbedding (groundFn)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

section
variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] (J : Site ↪ Site)
  (ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V) (A : Submodule Y.Cᵐᵒᵖ V) {Z : Deg H → Submodule Y.Cᵐᵒᵖ V} {r x : ℝ} {o : Prop} {a b e : Deg H}

abbrev onFn : X.self.Fn →+* Module.End Y.Cᵐᵒᵖ V := ρ.comp (pullFn Y J)

abbrev plain : Bridge.Plain Y.C Y.Fn where
  k := Y.C
  Φ := Y.C
  E := Y.Fn
  U := V
  ρ := ρ
  x := .id _
  j := .id _
  small := .id _
  x_emb _ := rfl
  swaps g T x a b := (Serves.out (K := Y.C) g T (emb Y.C Y.Fn <| x ·) a b).imp fun _ => .imp_right <| .imp_right fun e n =>
    (emb Y.C Y.Fn).injective (by simpa only [map_mul, map_smul] using! e n)
  sites := TestsBoundedBy.even
  room := le_rfl
  J := J
  Γ := A.toAddSubgroup
  smul_mem _ := A.smul_mem _

variable (Y) in
abbrev groundC : X.self.C →ₒ Y.C := UltraPower.map late (UltraPower.map late Y.change.j)

theorem groundFn_emb : ∀ c, groundFn Y (emb X.self.C X.self.Fn c) = emb Y.C Y.Fn (groundC Y c) := mk₂_surjective.forall.2 fun c => by
  simp only [groundFn, mk₂_apply, emb_mk, UltraPower.map_mk, Y.change.const]

abbrev bimodule : Bridge.Bimodule X.self.C X.self.Fn where
  k := X.self.C
  Φ := Y.C
  U := V
  x := onFn J ρ
  j := (plain J ρ A).bimodule.j.comp (groundC Y).toRingHom
  small := .id _
  hull Λ N := excess Y.C Λ (groundFn Y '' N) ∅
  L := (plain J ρ A).L
  even {u} c m := by
    have := (plain J ρ A).bimodule.even (groundC Y c) m
    rwa [← map_ev, ← groundFn_emb] at this
  odd m := ((plain J ρ A).bimodule.odd m).imp fun _ => .imp_right fun h c l => by
    have := h _ ((groundC Y).lies_iff.2 l)
    rwa [← map_oddEmbedding, ← groundFn_emb] at this
  smul_mem c m := by
    have := (plain J ρ A).bimodule.smul_mem (groundC Y c) m
    rwa [show od ((plain J ρ A).bimodule.small (groundC Y c)) = _ from (map_oddEmbedding (groundC Y) c).symm] at this

theorem onFn_ev : (onFn J ρ).comp ev = onFn (TestsBoundedBy.even.trans J) ρ := RingHom.ext fun s => congrArg ρ ((congrArg (QuaternionForms.move J) (map_ev (groundFn Y) s)).trans (Transport.move_trans ..))

variable {J ρ A}

theorem onFn_mem_gen_of_mem_sections {D D' s} : s ∈ X.self.secs D → ∀ v ∈ gen J ρ A D', onFn J ρ s v ∈ gen J ρ A (D + D') := by
  rintro ⟨s, m, rfl⟩
  exact fun v i => (congrArg (ρ · v ∈ _) (fn_pullRing Y J s)).mp (gen_maps (fun _ => X.self.all.mul m) i)

theorem IsImage.low (h : IsImage ρ r Z o) (am : IsAmple (Y.all.rich H) b) (ca : Cvx a) (ce : Cvx e) {C : Set X.self.Fn} (fin : C.Finite) (scalar : ∀ c ∈ C, Blur.True.IsScalar c)
    (spans : X.self.secs a ≤ ⨆ s ∈ C, (X.self.secs e).map (Variety.lmul _ s)) (z : 0 ≤ x) (big : .ofReal x ≤ Rk (Z (a + b)) ⊥) : (bimodule J ρ (Z (e + b))).Low C x := by
  obtain ⟨E, -, -, i, -, eq⟩ := id h
  replace eq := eq _ (ce.add (cvx am))
  obtain ⟨n, u, odd, top⟩ := E.plain.exists_odd (e + b)
  let v (k) : (plain J ρ (Z (e + b))).L := ⟨i.val _ (u k), eq.ge (Rk.le_closure _ ⟨_, rfl⟩), ∅, Set.empty_subset _, Set.countable_empty, (UltraPower.mk_surjective late).forall.2 fun c _ =>
    (congrArg (ρ · _) (fn_const Y c)).symm.trans ((i.comm (const_mem_sub c _) _).symm.trans ((congrArg _ (odd k c)).trans (map_smul ..)))⟩
  obtain ⟨k, low⟩ := (plain J ρ (Z (e + b))).low v (fin.image (groundFn Y)) (Set.forall_mem_image.2 fun c m => (scalar c m).map _) z <| by
    refine big.trans ((Rk.mono_left ((h.gen_eq J am ca).ge.trans (Covers.gen_le (Rk.closed_closure _) fun s m w k => ?_))).trans (Rk.closure_left ..).le)
    change ρ (Y.fn (pullRing Y J s)) w ∈ Rk.closure _
    rw [fn_pullRing]
    refine Submodule.iSup_induction _ (motive := fun s => ρ (pullFn Y J s) w ∈ Rk.closure _) ((spans.trans iSup_subtype'.le) ⟨s, m, rfl⟩) ?_ (by simp)
      fun _ _ a b => by simpa only [map_add] using! add_mem a b
    rintro c _ ⟨s, m, rfl⟩
    obtain ⟨γ, fix⟩ := exists_move_eq J (groundFn Y c)
    have mem := eq.le ((h.gen_eq J am ce).le ((add_zero e.1) ▸ onFn_mem_gen_of_mem_sections m w (by simpa using le_gen (J := J) (ρ := ρ) (X.self.all.one le_rfl) k)))
    change ρ (pullFn Y J (c.1 * s)) w ∈ Rk.closure _
    rw [map_mul, map_mul, show pullFn Y J c = _ from fix.trans (((scalar _ c.2).map (groundFn Y)).2 γ), Module.End.mul_apply, ← Submodule.mem_comap, ← Rk.closure_comap]
    refine Rk.closure_mono ?_ mem
    rw [← Submodule.map_top, ← top, Submodule.map_le_iff_le_comap, Submodule.span_le]
    exact Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, ⟨_, c.2, rfl⟩, k, trivial, rfl⟩
  refine ⟨k, fun N _ W Λ δ p l => ?_⟩
  let ι := Equiv.Set.image _ N (groundFn Y).injective
  let _ := Fintype.ofEquiv _ ι
  obtain ⟨u, le⟩ := low (groundFn Y '' N) (W.comap (.funLeft _ _ ι)) p ((Rk.comap_le _ ⊤ W).trans_lt l)
  rw [show (plain J ρ (Z (e + b))).bimodule.hull Λ _ = _ from congrArg (excess Y.C Λ · ∅) (Set.image_id _)] at le
  refine ⟨u, le.trans (Rk.mono_left ?_)⟩
  rw [iSup_image]
  refine iSup₂_mono fun c _ => iSup_mono fun j => ?_
  rintro _ ⟨_, ⟨φ, m, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, m, rfl⟩, congrArg₂ (fun s v => (plain J ρ (Z (e + b))).bimodule.x s v) (map_ev (groundFn Y) c) ?_⟩
  exact Fintype.sum_equiv ι _ _ fun a => congrArg (fun s => op (φ (ι a)) • (plain J ρ (Z (e + b))).bimodule.x s (u j)) (map_ev (groundFn Y) a.1)

end

variable {P K ι : Type} [Divisors P] [OpField K] {d e : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝓨 : Blur.True.Polarised K Unit e}
  {distant : Bool} (W : Widths X distant) (Q : ℕ → P → ℝ) (f : 𝓨.F →ₒ X.self.Fn)

structure FreeLatticeLimitHypotheses [NeZero e] : Prop where
  holds : W.Holds f 𝓨.tower Q
  nef (j : ℕ) : IsConvex (Q j)
  generates : Robustness.Bridge.Generates Q f
  sharp {ι : Type} {c : LevelIndexing ι} {𝒰 m} {B : ι → Bimodule X.self.C X.self.Fn} {Γ} : W.Grows Q f c 𝒰 B Γ m →
    (∀ t, ulim 𝒰 (fun q => Rk (c.row Q Γ t q) ⊥) = .ofReal (m * max (t : ℝ) 0 ^ e)) →
    (∀ q, ∀ ⦃N : Set X.F⦄ ⦃A ε Λ⦄, N.Finite → 0 < Λ → Among ε (X.self.embed '' N) A → excess X.k Λ N ∅ ≤ ε + (B q).hull Λ A) →
    Sharp f c 𝒰 (fun _ => Rk) (fun q => (B q).x.comp ev) (c.row Q Γ) (m / 𝓨.tower.v)

theorem hosts_freeLatticeLimit [NeZero e] {P₀ : Type} [Divisors P₀] {d₀} {X₀ : Summit.Model P₀ d₀} {π} {h : Far.Halves.Half X₀ X π} {Q far} (B : h.AveragingModelData 𝓨 Q far) : FreeLatticeLimitHypotheses B.Z (π ∘ Q) B.fn := by
  refine ⟨B.holds, fun j => h.pull (B.convex j), B.generates, fun grows size hull => ?_⟩
  let _ := B.consts
  obtain ⟨W, trim⟩ := B.exists_trim B.holds.mono
  refine Widths.IsAbsolute.sharp B.holds ⟨grows, fun _ => rfl, size, _, Bridge.wide, inferInstance, _, _,
    B.inside.widens fun ε p => (trim ε p).mono fun _ => And.right, fun ε p => (trim ε p).mono fun _ => And.left, B.hull.mono fun i same t A ε Λ _ pΛ p near => ?_⟩
  filter_upwards [trim _ (half_pos p), B.inside.eventually_excess t i pΛ (half_pos p)] with a trim rich q
  replace rich : _ ≤ _ + excess X.k _ (tens (od '' (B.hom '' _)) (h.pad (a.1 + 1) a.2)) ∅ := (same t Λ pΛ).trans rich
  have key := hull q (N := tens (od '' (B.hom '' 𝓨.tower.pad t i)) (h.pad (a.1 + 1) a.2)) (((((𝓨.tower.finite t i).image _).image _).image _).mul ((h.B.finite_pad ..).image _))
    (mul_pos pΛ (h.B.count_pos (b := a.1 + 1) a.1.succ_pos a.2))
    (by rw [Variety.image_tens (F := X.F), Robustness.Bridge.image_image_oddEmbedding (F := X.F), Set.image_image X.self.embed]; exact (near.map od).tens trim.2.2)
  exact sub_le_iff_le_add.2 (rich.trans ((add_le_add le_rfl key).trans (le_of_eq (by ring))))

variable (c : LevelIndexing ι) (𝒰 : Ultrafilter ι)

variable (e) in
structure HasVolumes (B : ι → P → ℝ) (v : ι → ℝ) (μ : ℝ) : Prop where
  pos : 0 < μ
  volumes : W.Volumes Q c 𝒰 (fun D q => .ofReal (X.vol (D + B q) / v q)) e (.ofReal μ)
  big {a : ℚ} {r : ℝ} : 0 < a → r < μ * a ^ e → ∃ j, ∀ᶠ q in 𝒰, r < X.vol ((a : ℝ) • Q j + B q) / v q

variable {W Q f c 𝒰} [NeZero e] {Y : ι → X.Over} {V : ι → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module (Y q).Cᵐᵒᵖ (V q)] {ρ : ∀ q, (Y q).Fn →+* Module.End (Y q).Cᵐᵒᵖ (V q)}
  {Z : ∀ q, Deg H → Submodule (Y q).Cᵐᵒᵖ (V q)} {B : ι → Deg H} {v : ι → ℝ} {m μ : ℝ}

set_option maxHeartbeats 800000 in
theorem FreeLatticeLimitHypotheses.isSharp (h : FreeLatticeLimitHypotheses W Q f) (runs : c.Runs 𝒰) (deg : ∀ j, Q j ∈ Deg H ∧ W.W j ∈ Deg H) (J : Site ↪ Site) (m0 : 0 < m) (free : ∀ q, IsImage (ρ q) (m / v q) (Z q) True)
    (am : ∀ q, IsAmple (X.self.all.rich H) (B q)) (vol : HasVolumes e W Q c 𝒰 (B · |>.1) v μ) : letI Γ D q := gen (TestsBoundedBy.even.trans J) (ρ q) (Z q (B q)) D
    W.Lattices Q c 𝒰 (fun _ => Rk) (fun q => onFn (TestsBoundedBy.even.trans J) (ρ q)) Γ ∧ (∀ t, ulim 𝒰 (fun q => Rk (c.row Q Γ t q) ⊥) = .ofReal (m * μ * max (t : ℝ) 0 ^ e)) ∧
      Sharp f c 𝒰 (fun _ => Rk) (fun q => onFn (TestsBoundedBy.even.trans J) (ρ q)) (c.row Q Γ) (m * μ / 𝓨.tower.v) := by
  let Γ D q := gen (TestsBoundedBy.even.trans J) (ρ q) (Z q (B q)) D
  let Q' j : Deg H := ⟨_, (deg j).1⟩; let W' j : Deg H := ⟨_, (deg j).2⟩
  have cQ (j) : Cvx (Q' j) := h.nef j
  have cW (j) : Cvx (W' j) := W.convex j
  have eq (q) {a : Deg H} (x : Cvx a) : Γ a q = Z q (a + B q) := (free q).gen_eq _ (am q) x
  have len (q) {a : Deg H} (x : Cvx a) : Rk (Γ a q) ⊥ = .ofReal m * .ofReal (X.vol (a.1 + B q) / v q) := by
    rw [eq q x, ((free q).len (x.add (cvx (am q)))).2 trivial, ← ENNReal.ofReal_mul m0.le, div_mul_eq_mul_div, mul_div_assoc]; rfl
  have lim {a : ι → Deg H} (x : ∀ q, Cvx (a q)) := (congrArg (ulim 𝒰) (funext fun q => len q (x q))).trans (ultralimit_const_mul ENNReal.ofReal_ne_top)
  have volumes : W.Volumes Q c 𝒰 (fun D q => Rk (Γ D q) ⊥) e (.ofReal m * .ofReal μ) :=
    ⟨fun {t} z => ((mul_assoc ..).trans_le (mul_le_mul_right (vol.volumes.lower z) _)).trans (lim fun q => (cQ (c.idx q)).smul (x := t) (by positivity)).ge, fun {t} z =>
      (mul_assoc (G := ℝ≥0∞) .. ▸ ENNReal.Tendsto.const_mul (vol.volumes.upper z) (.inr ENNReal.ofReal_ne_top)).congr' (eventually_nhdsWithin_of_forall fun ε p =>
        (lim fun q => ((cQ (c.idx q)).smul (x := t) (by positivity)).add ((cW (c.idx q)).smul (le_of_lt p))).symm)⟩
  obtain ⟨L, size⟩ := volumes.lattices (ℓ := fun _ => Rk) (act := fun q => onFn (TestsBoundedBy.even.trans J) (ρ q)) (by finiteness) h.holds.nonneg runs onFn_mem_gen_of_mem_sections
  have pos := mul_pos m0 vol.pos
  simp only [← ENNReal.ofReal_mul m0.le, ← ENNReal.ofReal_mul pos.le] at size
  refine ⟨L, size, ?_⟩
  simp only [← onFn_ev] at L ⊢
  let w q : Deg H := (1 / (c.term q + 1) : ℝ) • W' (c.idx q)
  have cw (q) : Cvx (w q) := (cW _).smul (by positivity)
  refine h.sharp (B := fun q => bimodule J (ρ q) (Z q (w q + B q))) (Γ := Γ) ⟨pos, L, fun ε p => (runs.width_le (Z := W) p).mono fun q l u i => gen_mono l ((eq q (cw q)).ge i.1),
    fun {a r} a0 r0 lt => ?_⟩ size fun q N A ε Λ fin p near => ?_
  · obtain ⟨j, big⟩ := vol.big a0 ((div_lt_iff₀' m0).2 (lt.trans_eq (mul_assoc ..)))
    choose C sub fin spans using fun i : ℕ => h.generates j a0 (Nat.one_div_pos_of_nat (n := i))
    have ca := (cQ j).smul (x := a) (by positivity)
    refine ⟨C, sub, fin, (big.and (runs.later fun _ => j)).mono fun q ⟨big, l⟩ => (free q).low (am q) ca (cw q) ((fin _).image _)
      (Set.forall_mem_image.2 fun _ m => (𝓨.tower.scalar (sub _ m)).map f) ((spans (c.term q)).trans ?_) r0.le ?_⟩
    · rw [iSup_image]
      exact iSup₂_mono fun _ _ => Submodule.map_mono (IsCleared.sections_le_of_le (smul_le_smul_of_nonneg_left ((h.holds.le j).trans (W.mono l)) (by positivity)))
    rw [← eq q ca, len q ca, ← ENNReal.ofReal_mul m0.le]; exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀' m0).1 big).le
  obtain ⟨y, small, near⟩ := near
  refine ((Y q).full.change.excess N fin Λ p).ge.trans ((excess_triangle ..).trans (add_le_add ((excess_le_norm (y := groundFn (Y q) y)
    (Set.image_subset_iff.2 fun a m => ?_)).trans (by simpa)) le_rfl))
  obtain ⟨b, m, dvd⟩ := near _ ⟨a, m, rfl⟩
  exact Submodule.mem_sup.2 ⟨groundFn (Y q) b, m.elim (by simp +contextual) (Submodule.subset_span ⟨b, ·, rfl⟩), _, map_dvd (groundFn (Y q)) dvd,
    by rw [← map_add, add_sub_cancel]; exact groundFn_embed ..⟩

end FormsAsCovers.Summit.Robustness.Covers
