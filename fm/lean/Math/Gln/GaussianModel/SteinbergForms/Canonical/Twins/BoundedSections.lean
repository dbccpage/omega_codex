import Gln.GaussianModel.SteinbergForms.Canonical.Twins.SectionsInLattice
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.SingleFibreBounds

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Lengths (Reads value)

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι] {S U : Set Site} {θ ε e b c k l τ : ℝ} {u w : Width} {M : K.Mod ι}

theorem exists_hall {J} (i : M ≤ ball 0) (s : S.Countable) (u : U.Countable) (d : Disjoint U S) (o : Lies S M) (j : Lies (S ∪ U) J) (k₀ : 0 ≤ k) (e₀ : 0 < e) :
    ∃ N ≤ M, Lies Uᶜ N ∧ rk (span N) ≤ k ∧ ∃ I ≤ ball 0, Lies U I ∧ k * dep θ (ball 0 : K.Mod Unit) I + dep θ (I • M) J ≤ dep θ N J + e := by
  obtain l | l := le_total (rk (span M)) k
  · exact ⟨M, le_rfl, by sites, l, _, le_rfl, by simp, by simp [dep_of_le (N := ball 0) (inf_le_right.trans le_sup_right), e₀.le]⟩
  have eq (I : K.Mod Unit) (N : K.Mod ι) : I ⊡ N = (I • N).reindex (Equiv.punitProd ι).symm := by simp [smul_eq_product]
  have w : (ball 0 : K.Mod Unit) ⊡ M ≲ (ball θ ⊔ J).reindex (Equiv.punitProd ι).symm := by rw [eq, ball_smul]; within
  obtain ⟨G, Q, -, off, oG, -, r, h⟩ := exists_hall_family' (fun _ : Unit => w) s u l e₀
  obtain ⟨I, a, v, oI, m⟩ := exists_hallLen'_eq k w s
  replace oI := oI U (by simp) (by sites)
  have b := (smul_le_self a).trans i
  have x := m.trans_le (h ()).2.2
  rw [eq, eq, ball_smul, twist_zero, len_reindex _ _ _, len_reindex _ _ _] at x
  refine ⟨M ⊓ sub G, inf_le_left, by sites, r ▸ rk_mono (by simp), I, a, oI, ?_⟩
  grw [dep_eq le_rfl, dep_eq b, dep_eq (inf_le_of_left_le i), len_mono_right _ (le_sup_right (b := I)), x]

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {X : Target Y} {σ : Scales} {A B : Y.Pt → K.Sub ι} {r r' : Reader X} {g : Equiv.Perm Site}
  {T : Stalk K X.G X.P}
set_option linter.unusedSectionVars false

theorem Pair.exists_boundedly_many_sections (h : Pair S r r' g) (ℓ : Line X S B w b τ) (wide : ∀ i, τ < r.R.width i) (le : ∀ i, r.R.width i + w i + r'.R.width i < u i) (p : 0 < θ)
    (size : r'.size = r'.R.unit * c) {C} (big : c * b * C ≤ k) (k₀ : 0 ≤ k) (c₀ : 0 ≤ c * b) (ε₀ : 0 < ε) (i : M ≤ ball 0) (o : Lies (r'.R.sites ∪ S) M)
    (gen : ∀ᶠ ψ in X.G.thin, ∀ I ≤ ball 0, Lies r.R.sites I →
      ψ.area * (r.R.unit * θ * (1 - ε) - C * dep θ (ball 0) I) ≤ Y.gauss.mean fun y => dep θ I (sub (r.Z ψ y))) :
    ∀ᶠ ψ in X.G.thin, ∃ N ≤ move g M, Lies r.R.sitesᶜ N ∧ rk (span N) ≤ k * (r'.R.unit * ψ.area) ∧
      ψ.area * (r'.R.unit * r.length θ B (ball 0) + r.R.unit * r'.length θ B M - r.R.unit * r'.R.unit * θ * (b * (c * ε + X.G.vol u) + ε)) ≤
        r.length θ (r'.pad g ψ B) N := by
  filter_upwards [h.product ℓ le_rfl wide le ℓ.countable p, Cell.tendsto_star_thin.eventually gen, r'.thin, Cell.thin_ne_zero] with ψ x y t z
  have := r.R.unit_pos; have := r'.R.unit_pos; have := Cell.area_pos.2 z
  have s := ℓ.countable.union (r'.R.countable.image g)
  have a := ℓ.fam.inl.sup ((h.fam t.1).pow (ι := ι)).inr
  have m := Lies.copy (Set.union_comm .. ▸ o) h.fix
  have d := h.off.union_right h.apart
  have j := (move_le_ball (g := g)).2 i
  obtain ⟨N, l, oN, rN, I, iI, oI, z⟩ := exists_hall (θ := θ) (J := r.kernel θ (r'.pad g ψ B)) (k := k * (r'.R.unit * ψ.area))
    (e := ψ.area * r.R.unit * r'.R.unit * θ * ε) j s r.R.countable d m
    (Lies.lies_submodulePreimage (by have := a.reads.on s a.on; have := r.subset; unfold Reader.pad; sites) (On.inr (on_wide r.on_ρ))) (by positivity) (by positivity)
  rw [← r.length_eq (l.trans j), ← r.length_eq ((smul_le_self iI (Lies.apart oI m d)).trans j)] at z
  have := dep_nonneg θ (ball 0) I
  rw [Cell.area_star] at y; rw [size] at x
  exact ⟨N, l, oN, rN, by linear_combination x I iI M i oI o + r'.R.unit * (c * b) * y I iI oI + z + r'.R.unit * ψ.area * dep θ (ball 0) I * big⟩

theorem Reader.exists_diagonal (r : Reader X) (m : T ∈ X.V.frames) (d : Disjoint T.sites (g '' r.R.sites))
    (l : X.G.vol (T.width + r.R.width) < (1 + e) * X.G.vol T.width) : ∃ᶠ ψ in X.G.thin, ∃ Γ, On (g '' r.R.sites ∪ T.sites) Γ ∧
      exc T.space Γ ≤ (1 + e) * (r.R.unit * ψ.area) * rk T.space ∧ ∀ᶠ β in X.G.thin, ∀ y, Γ ≤ T.K (X.pt y) β ⊔ perm g (r.Z ψ y) := frequently_iff.2 fun {s} h => by
  obtain ⟨V, v, δ, δ₀, h⟩ := Cell.eventually_thin.1 h
  obtain ⟨c, l, l'⟩ := exists_between l
  obtain ⟨χ, z, supp, peak, f, f', vol⟩ := (Cell.thin_ne_zero.and <| (Cell.thin_support v).and <| (Cell.thin_peak_le (w := fun _ => δ) fun _ => δ₀).and <|
    (X.thin_fits m).and <| r.thin.and (thin_vol X _ l)).exists
  replace z := Cell.area_pos.2 z
  obtain ⟨a, a₀, pos, big⟩ := ((χ.tendsto_area_lower.eventually_const_lt z).and
    ((χ.tendsto_area_lower.const_mul _).eventually_const_le (mul_lt_mul_of_pos_right l' z))).exists_gt
  have le := χ.lower_le_self a
  obtain ⟨Δ, star, box⟩ := X.pair f (X.move f'.1 g) d
  have := T.on_space; have := r.R.on_space; have := r.on_ker; have := T.unit_pos; have := r.R.unit_pos
  refine ⟨_, h _ (Cell.area_pos.1 pos) ((Cell.supp_subset le).trans supp) fun i => (Cell.peak_mono le i).trans (peak i), Δ ⊔ perm g r.pack.φ.ker,
    Class.sup _ (On.mono star.on (by simp)) (by sites), ?_, (χ.thin_inGraphs a₀).mono fun β i y => ?_⟩
  · have s := inf_pow_sup (X := T.space) (Q := perm g r.R.space) (Q' := perm g r.pack.φ.ker) (by sites) (by sites)
    rw [← Hom.map_sup, r.pack.compl.sup_eq_top, Lax.map_top, pow_top, inf_top_eq, pow_unit, pow_unit] at s
    have x := star.le_one
    simp only [Stalk.move_space, Stalk.move_unit, Stalk.move_width] at x
    nth_rw 1 [s]
    grw [excess_sup_sup, excess_eq_zero₂.2 inf_le_right, T.rk_space]; linear_combination x + T.unit * r.R.unit * (χ.area * vol + big)
  · grw [box y i, Z, Hom.map_sup, sup_assoc]; rfl

structure Solves (T : Stalk K X.G X.P) (B : Y.Pt → K.Sub ι) (I : Y.Pt → K.Mod ι) (U : Set Site) (D E : Filling.Divisor n) (θ e k l : ℝ) (R : Set Site) where
  ν : ℝ
  sites : Set Site
  Z : Y.Pt → K.Sub Unit
  Γ : K.Sub Unit
  S : K.Mod ι
  pos : 0 < ν
  small : 2 * ν ≤ 1 ∧ k * ν ≤ 1
  countable : sites.Countable
  off : Disjoint (Y.sites ∪ T.sites ∪ U) sites
  fam : Fam Y sites Z
  on_Γ : On (sites ∪ T.sites) Γ
  lies : Lies Rᶜ S
  exc_eq (y) : exc ⊤ (Z y) = ν
  corank : exc T.space Γ ≤ (1 + e) * ν * rk T.space
  box : ∀ᶠ β in X.G.thin, ∀ y, Γ ≤ T.K (X.pt y) β ⊔ Z y
  le : S ≤ ball 0
  rk_le : rk (span S) ≤ k * ν
  inside : (Y.gauss.mean fun y => dep θ S (I y ⊔ sub ((Z y).pow _))) ≤ e * θ * ν
  spans : ν * l ≤ probe Y E θ (fun y => B y ⊔ (Z y).pow _) S (lat (Y.frame D))

theorem Solves.exists_move {I D E} (s : Solves T B I U D E θ e k l Y.sites) (b : Fam Y U B) (u : U.Countable) (o : ∀ y, Lies U (I y)) (d : Disjoint T.sites (Y.sites ∪ U)) :
    ∃ t : Solves T B I U D E θ e k l (Y.sites ∪ T.sites), t.ν = s.ν ∧ ∀ y, dep θ t.S (I y ⊔ sub ((t.Z y).pow _)) = dep θ s.S (I y ⊔ sub ((s.Z y).pow _)) := by
  obtain ⟨V, dV, v, oS⟩ := Lies.exists_countable s.lies
  have c := u.union s.countable
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint (Y.countable.union c) v T.countable (by have := s.off; sites)
  have a := b.inl.sup (s.fam.pow (ι := ι)).inr
  have eq y : dep θ (move g s.S) (I y ⊔ sub ((s.Z y).pow _)) = dep θ s.S (I y ⊔ sub ((s.Z y).pow _)) := by
    rw [← dep_move g s.S, Lies.fixed (X := _ ⊔ _) (by have := s.fam.on; sites) fix]
  refine ⟨{ s with S := move g s.S, lies := Lies.mono (Lies.image oS g) ?_, le := move_le_ball.2 s.le, rk_le := by simpa using s.rk_le,
                   inside := s.inside.trans' (Y.gauss.mean.congr eq).le, spans := s.spans.trans_eq ?_ }, rfl, eq⟩
  · rintro _ ⟨x, m, rfl⟩ (k | k)
    exacts [dV m (g.injective (fix _ (.inl k)) ▸ k), off.notMem_of_mem_left k ⟨x, m, rfl⟩]
  · rw [probe, probe, ← len_move g, move_product, Lies.fixed (Lies.inl (Lies.act (lies_lat.2 (Y.on_frame D)) (Y.gauss.on_jet D E))) fix,
      Lies.fixed (X := _ ⊔ _) (by have := a.reads.on c a.on; sites) fix]

theorem Reader.length_anti (r : Reader X) (a : Fam Y S A) (b : Fam Y U B) (l : B ≤ A) : r.length θ A M ≤ r.length θ B M := by
  unfold length; gcongr; exact b.reads.mono a.reads l

theorem Pure.slow (pure : Pure X σ) (packs : X.Packs σ.div) (w₀ : w.Pos) (b₀ : 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ δ₀ > 0, ∀ e > 0,
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ {N θ η U q c t a I l} {B : Y.Pt → K.Sub (Fin N)} {T}, 1 ≤ θ → 0 < η → η ≤ δ → (σ.chart Y).IsLine θ η w q c t a B → X.IsLine w η B →
      (σ.chart Y).Generates θ δ δ w a → (σ.chart Y).Holds θ (e / 4) l w q I → Fam Y U B → U.Countable → Disjoint Y.sites U → T ∈ X.V.frames →
        T.width = (fun _ => δ₀) → Disjoint T.sites (Y.sites ∪ U) → (Solved X U θ (e / 4 / 8) fun y => (rowAt t y).submodulePreimage (ball θ ⊔ I y)) →
          Nonempty (Solves T B (fun y => (rowAt t y).submodulePreimage (ball θ ⊔ I y)) U (σ.div fun _ => ε) (σ.div (w + fun _ => ε)) θ e k (l - b * θ) (Y.sites ∪ T.sites)) := by
  have W := pure.wide packs
  have κ₀ := σ.unit_pos Y
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(Continuous.tendsto (f := fun ε : ℝ => σ.unit Y * ((1 + ε) * (X.G.vol (w + fun _ => ε) * ε + X.G.vol (w + fun _ => 4 * ε)) + 3 * ε +
    8 * ε * X.G.vol (w + fun _ => ε) - X.G.vol w)) (by fun_prop) 0).eventually_le_const (u := b) (by simpa [← Pi.zero_def])] with ε small (ε₀ : 0 < ε)
  obtain ⟨C, C₀, gen⟩ := W.generates (v := fun _ => ε) (fun _ => ε₀) ε₀
  have z₀ : (w + fun _ => ε).Pos := fun i => add_pos (w₀ i) ε₀
  have c₀ := X.G.vol_pos z₀
  filter_upwards [eventually_ge_atTop (X.G.vol (w + fun _ => ε) * (1 + ε) * C), eventually_ge_atTop 0] with k big k₀ δ₀ pos e e₀
  filter_upwards [eventually_le_nhds (half_pos ε₀), eventually_le_nhds (show 0 < e / 4 by positivity),
    (Continuous.tendsto (f := fun δ : ℝ => X.G.vol ((fun _ => δ₀) + fun _ => 2 * δ)) (by fun_prop) 0).eventually_lt_const
      (u := (1 + e) * X.G.vol fun _ => δ₀) (by simp [← Pi.zero_def, pos, e₀])] with δ δε δe narrow
  intro N θ η U q c t a I l B T one η₀ ηδ h line g holds fam u d m width dT solved
  have θ₀ : 0 < θ := by positivity
  have δ₀ := η₀.trans_le ηδ
  obtain ⟨V, A, ℓ, p', d', UV, BA, full, M, i, oM, long, inside⟩ :=
    exists_solution (ε := ε) W packs h line g holds fam u d solved one w₀ η₀ ηδ (by linarith) δe
  obtain ⟨p, off⟩ := packs (fun _ => ε) (fun _ => ε₀) _ ℓ.countable
  replace off : Disjoint p.R.sites V := by have := p'.sites_eq.ge; rw [p.sites_eq]; sites
  let r := Scales.reader p (w + fun _ => ε); let r' := Scales.reader p' (w + fun _ => ε)
  obtain ⟨g, pair, dg⟩ := exists_pair (r := r) (r' := r') ℓ.countable T.countable off d'
  have few := pair.exists_boundedly_many_sections (u := w + fun _ => 4 * ε) (C := C) ℓ (fun _ => by simp [r, Reader.R, p.width_eq]; linarith)
    (fun _ => by simp [r, r', Reader.R, p.width_eq, p'.width_eq]; linarith) θ₀ (Scales.size_eq p' z₀) (big.trans' (by gcongr; linarith)) k₀ (by positivity) ε₀ i oM
    (gen θ one p)
  have tiny k := ((Cell.tendsto_area_thin (G := X.G) |>.const_mul p'.R.unit).const_mul k).eventually_le_const (u := 1) (by simp)
  obtain ⟨ψ, ⟨Γ, oΓ, corank, box⟩, ⟨S, le, oS, rS, spans⟩, inside, z, thin, tiny⟩ := ((r'.exists_diagonal (e := e) m dg (by rwa [width, p'.width_eq])).and_eventually
    (few.and <| inside.and <| Cell.thin_ne_zero.and <| r'.thin.and <| (tiny 2).and (tiny k))).exists
  replace z := Cell.area_pos.2 z
  have iS := le.trans (move_le_ball.2 i)
  have Z := pair.fam thin.1
  refine Exists.nonempty <| Solves.exists_move ⟨_, _, _, Γ, S, mul_pos p'.R.unit_pos z, tiny, r'.R.countable.image g,
    ((pair.apart.mono_left r.subset).union_left dg).union_left (pair.fresh.mono_left (UV.trans (by simp))), Z, oΓ, Lies.mono oS (compl_le_compl r.subset),
    r'.excess_top_perm_eq thin.1 g, corank, box, iS, rS, inside.trans' (Y.gauss.mean.mono fun y => ?_), ?_⟩ fam u (solved.lies · |>.1) dT
  · grw [le, ← dep_move g M, Hom.map_sup, Lies.fixed (solved.lies y).1 fun s m => pair.fix s (UV m), Lax.map_pow, Lax.map_pow, move_sub]; rfl
  have b := (fam.mono UV).inl.sup (Z.pow (ι := Fin N)).inr
  replace spans := spans.trans (r.length_anti (ℓ.fam.inl.sup Z.pow.inr) b fun y => sup_le_sup_right (BA y) _)
  rw [r.length_eq_probe_of_disjoint_sites b (ℓ.countable.union (r'.R.countable.image g)) iS (off.union_right pair.apart) oS,
    r.length_eq_probe_of_disjoint_sites ℓ.fam ℓ.countable le_rfl off (by simp), show r.R.unit = _ from Scales.unit_eq p, show r'.R.unit = _ from Scales.unit_eq p'] at spans
  have q₀ := pos_of_mul_pos_left (Scales.unit_eq p ▸ p.R.unit_pos) κ₀.le
  have := rk_nonneg p'.Q; have := X.G.vol_pos (w := w + fun _ => 4 * ε) fun i => add_pos (w₀ i) (by positivity)
  have v := X.G.vol_mono (b := w + fun _ => δ) (w₀ · |>.le) fun _ => by simp [δ₀.le]
  have h₁ : δ ≤ ε := by linarith
  have h₂ := ηδ.trans h₁
  rw [Scales.unit_eq]; refine le_of_mul_le_mul_left ?_ q₀
  linear_combination spans + ψ.area * σ.unit Y * rk p.Q * (long + rk p'.Q * (full + θ * (small + σ.unit Y * (v + 2 * h₁ +
    (X.G.vol (w + fun _ => ε) * (ε + 8) + X.G.vol (w + fun _ => 4 * ε)) * h₂))))

end SteinbergForms.Canonical.PairedFactors
