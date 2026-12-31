import Gln.GaussianModel.Varieties.Pascal.FramedLine

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations Filter Topology RankTwoForms.Planes Lin.Sub Real
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} {α ι : Type} [Finite α] [Finite ι]

def diag : (α → L.Map Unit Unit) →+* L.Map α α where
  toFun a := (Lin.Map.comp (.ofMat (.pull (·, ()))) ((Lin.Map.pi a).comp (.ofMat (.pull Prod.fst)))).copy (fun x i => a i (fun _ => x i) ()) (by simp)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem diag_apply (a : α → L.Map Unit Unit) (x i) : diag a x i = a i (fun _ => x i) () := rfl

variable [World L] (W : AllFields τ L) {x y : τ → Qbar} {C D E : L.Div} {b c r s : ℝ} {m n : τ → ℕ}

theorem diag_mem {u : L.Map Unit Unit} {K : L.Sub α} (i : Indep u.graph K) {x} (m : x ∈ K) : diag (fun _ => u) x ∈ K := mem_of_rk_tens (rk_tens i) m

theorem commute_diag {u : L.Map Unit Unit} {f : L.Map α α} (i : Indep u.graph f.graph) : Commute f (diag fun _ => u) :=
  Lin.Map.ext fun x => Lin.Map.mem_graph.1 (diag_mem i (f.rel_graph.2 (rfl (a := f x))))

theorem mor_diag {a : α → L.Map Unit Unit} (h : ∀ i, (a i).Mor 0 fun _ => D) : (diag a).Mor 0 fun _ => D := by
  classical
  have := Fintype.ofFinite α
  exact .of_entries (a := fun k i => if k = i then a i else 0) (fun k i => by split; exacts [h i, .zero]) (by simp [diag_apply, DFunLike.ite_apply, ite_apply])

theorem mor_comp {κ : Type} [Finite κ] {g : L.Map α κ} {f : L.Map ι α} {T} (h : g.Mor 0 fun _ => C) (k : f.Mor T fun _ => D) (l : C + D ≤ E) :
    (g.comp f).Mor T fun _ => E := ((h.add_const D).mono (by simp) fun _ => l).comp k

def anyFrame (Q : Width τ) : Frame W Q := (Frame.exists_fresh Q W Set.countable_empty).choose

def num (x : τ → Qbar) : L.Map Unit Unit := (anyFrame W (.N τ)).act fun i => x i • 1

variable (α) in
abbrev scalar (x : τ → Qbar) : L.Map α α := diag fun _ => num W x

def Ordinary (D : L.Div) : Prop := ∃ B ≥ (0 : ℝ), ∃ d > (0 : ℕ), D ≤ B • W.infty - W.size d

def Tame (f : L.Map α α) : Prop := ∃ D, Ordinary W D ∧ f.Mor 0 fun _ => D

variable {W}

theorem entries_smul {P} [SumClosed P] {κ : τ → Type} [∀ i, DecidableEq (κ i)] (h : P x) : Entries P fun i => x i • (1 : Matrix (κ i) (κ i) Qbar) := fun y m => by
  obtain e | e := Ultrafilter.eventually_or.1 (m.mono (q := fun i => x i = y i ∨ 0 = y i) fun i ⟨u, v, e⟩ => by by_cases u = v <;> simp_all)
  exacts [SumClosed.congr h e, SumClosed.congr SumClosed.zero e]

theorem num_one : num W (fun _ => 1) = 1 := by simp [num, Acts.act_one]

theorem num_congr (h : Adm x) (e : ∀ᶠ i in τ.𝒰, x i = y i) : num W x = num W y := Acts.act_congr _ (entries_smul h) (e.mono fun _ e => by rw [e])

theorem num_add (h : Adm x) (k : Adm y) : num W (fun i => x i + y i) = num W x + num W y := by simp [num, add_smul, Acts.act_add _ (entries_smul h) (entries_smul k)]

theorem act_smul {Q} (F : Frame W Q) (h : Adm x) {a} (k : Entries Adm a) : (F.act fun i => x i • a i) = num W x * F.act a := by
  simp [num, Frame.scalar_eq _ F h, ← F.act_mul (entries_smul h) k]

theorem num_mul (h : Adm x) (k : Adm y) : num W (fun i => x i * y i) = num W x * num W y := by simpa only [smul_smul] using! act_smul _ h (entries_smul k)

theorem indep_num (h : Adm x) (K : L.Sub ι) : Indep (num W x).graph K := On.indep_compl (Frame.on_scalar _ h) (by simp)

theorem scalar_scalar (h : Adm x) (k : Adm y) (u) : scalar α W x (scalar α W y u) = scalar α W (fun i => x i * y i) u := by simp only [scalar, num_mul h k]; rfl

theorem scalar_add (h : Adm x) (k : Adm y) {z} (e : ∀ᶠ i in τ.𝒰, x i + y i = z i) (u) : scalar α W x u + scalar α W y u = scalar α W z u := by
  simp only [scalar, ← num_congr (h.add k) e, num_add h k]; rfl

theorem scalar_one (u) : scalar α W (fun _ => 1) u = u := by simp only [scalar, num_one]; rfl

theorem mor_scalar (h : W.Size D x) : (scalar α W x).Mor 0 fun _ => D := mor_diag fun _ => Frame.mor_act _ (entries_smul h)

theorem smul_infty_le (l : b ≤ c) : b • W.infty ≤ c • W.infty := fun z => mul_le_mul_of_nonneg_right l (W.infty_nonneg z)

namespace Ordinary

theorem mono : Ordinary W E → D ≤ E → Ordinary W D | ⟨B, b, d, p, h⟩, l => ⟨B, b, d, p, l.trans h⟩

theorem infty (b : ℝ) : Ordinary W (b • W.infty) := ⟨|b|, by simp, 1, one_pos, by rw [Nat.cast_one, W.size_one, sub_zero]; exact smul_infty_le (le_abs_self b)⟩

theorem zero : Ordinary W 0 := (infty 0).mono (zero_smul ℝ _).ge

theorem add : Ordinary W D → Ordinary W E → Ordinary W (D + E)
  | ⟨B, b, d, p, h⟩, ⟨B', b', d', p', h'⟩ => ⟨B + B', by positivity, d * d', by positivity, (add_le_add h h').trans_eq <| by
    have := W.size_rat_mul (a := d) (b := d') (by positivity) (by positivity); push_cast at this ⊢; rw [this]; module⟩

theorem exists_nonneg : Ordinary W D → ∃ E, Ordinary W E ∧ 0 ≤ E ∧ D ≤ E
  | ⟨B, b, d, p, h⟩ => ⟨max B (log d) • W.infty - W.size d, ⟨_, by positivity, d, p, le_rfl⟩,
    sub_nonneg.2 (le_trans (by simpa using W.size_int_le d) (smul_infty_le (le_max_right ..))), h.trans (sub_le_sub_right (smul_infty_le (le_max_left ..)) _)⟩

theorem sup (h : Ordinary W D) (k : Ordinary W E) : Ordinary W (D ⊔ E) :=
  let ⟨_, h, a, b⟩ := h.exists_nonneg; let ⟨_, k, c, d⟩ := k.exists_nonneg
  (h.add k).mono (sup_le (le_add_of_le_of_nonneg b c) (le_add_of_nonneg_of_le a d))

theorem prime (p) (b : ℝ) : Ordinary W (b • W.splitting.div p) := by
  have one : Ordinary W (log p • W.splitting.div p) := ⟨log p, by positivity, p, p.2.pos, le_of_eq (by rw [W.size_prime]; module)⟩
  obtain ⟨k, l⟩ := Archimedean.arch b (log_pos (x := p) (mod_cast p.2.one_lt))
  refine mono (E := k • log p • W.splitting.div p) (k.rec (by simpa using zero) fun k h => by simpa only [succ_nsmul] using h.add one) ?_
  rw [← smul_assoc]; exact fun z => mul_le_mul_of_nonneg_right l (W.splitting.div_nonneg p z)

theorem divisor (D) : Ordinary W (W.rat.divisor D) := by
  induction D using Finsupp.induction_linear with
  | zero => simpa using zero
  | add _ _ a b => simpa using a.add b
  | single v b =>
    rw [Maass.Wide.divisor, Finsupp.linearCombination_single]
    obtain _ | v := v
    · exact infty b
    obtain ⟨p, e⟩ := Theta.ratPrimes.surjective ⟨v, Theta.pnorm_rat v ▸ Subtype.prop _⟩
    simpa [AllFields.splitting, e] using prime (W := W) p b

end Ordinary

namespace Tame
variable {f g : L.Map α α}

theorem of_neutral (h : Neutral f.graph) : Tame W f := ⟨0, .zero, Lin.Map.mor_zero_iff.2 h⟩
theorem zero : Tame W (0 : L.Map α α) := ⟨0, .zero, .zero⟩
theorem neg : Tame W f → Tame W (-f) | ⟨_, o, h⟩ => ⟨_, o, h.neg⟩
theorem mul : Tame W f → Tame W g → Tame W (f * g) | ⟨_, o, h⟩, ⟨_, p, k⟩ => ⟨_, o.add p, mor_comp h k le_rfl⟩

theorem add : Tame W f → Tame W g → Tame W (f + g)
  | ⟨_, o, h⟩, ⟨_, p, k⟩ => ⟨_, o.sup p, (h.mono (by simp) (by simp)).add (k.mono (by simp) (by simp))⟩

protected theorem diag {a : α → L.Map Unit Unit} (h : ∀ i, Tame W (a i)) : Tame W (diag a) := by
  choose D o h using h
  have : Nonempty {D // Ordinary W D} := ⟨0, .zero⟩
  obtain ⟨E, l⟩ := Directed.finite_le (r := (· ≤ ·)) (f := Subtype.val (p := Ordinary W)) (fun D E => ⟨⟨_, D.2.sup E.2⟩, by simp⟩) fun i => ⟨D i, o i⟩
  exact ⟨E, E.2, mor_diag fun i => (h i).mono (by simp) fun _ => l i⟩

theorem act {Q} (F : Frame W Q) {a} (h : Entries Adm a) : Tame W (F.act a) := let ⟨D, _, s⟩ := W.exists_size h; ⟨_, .divisor D, F.mor_act s⟩

end Tame

structure Grows (m : τ → ℕ) (b : ℝ) : Prop where
  pos (i) : 0 < m i
  lim : Tendsto (fun i => log (m i) / τ.N i) τ.𝒰 (𝓝 b)

structure EventuallyCoprime (m : τ → ℕ) (b : ℝ) : Prop extends Grows m b where
  coprime {d} : 0 < d → ∀ᶠ i in τ.𝒰, (m i).Coprime d

theorem size_of_le {k : τ → ℤ} {y : τ → ℝ} (h : Tendsto (fun i => log (y i) / τ.N i) τ.𝒰 (𝓝 b)) (l : ∀ᶠ i in τ.𝒰, |(k i : ℝ)| ≤ y i) : W.Size (b • W.infty) (k ·) :=
  .of_int fun c p => by
    filter_upwards [l, h.eventually_le_const p] with i l h
    exact l.trans ((le_exp_log _).trans (exp_le_exp.2 ((div_le_iff₀ (mod_cast τ.N_pos i)).1 h)))

namespace Grows

theorem mul (h : Grows m b) (k : Grows n c) : Grows (fun i => m i * n i) (b + c) :=
  ⟨fun i => Nat.mul_pos (h.pos i) (k.pos i), by simpa [log_mul, (h.pos _).ne', (k.pos _).ne', add_div] using h.lim.add k.lim⟩

theorem pow {d : ℕ} (p : 0 < d) (k : ℕ) : Grows (fun i => d ^ (k * τ.N i)) (k * log d) :=
  ⟨fun _ => by positivity, tendsto_const_nhds.congr fun i => by have := τ.N_pos i; simp [field]⟩

theorem nonneg (h : Grows m b) : 0 ≤ b := ge_of_tendsto' h.lim fun _ => by positivity

theorem size (h : Grows m b) : W.Size (b • W.infty) (m ·) := by simpa using size_of_le (W := W) (k := (m ·)) h.lim (by simp)

theorem adm (h : Grows m b) : Adm fun i => (m i : Qbar) := by
  simpa using Adm.int (n := (m ·)) ((h.lim.eventually_le_const (lt_add_one b)).mono fun i l => by
    simpa using (le_exp_log _).trans (exp_le_exp.2 ((div_le_iff₀ (mod_cast τ.N_pos i)).1 l)))

theorem bezout (h : Grows m b) (k : Grows n c) (co : ∀ᶠ i in τ.𝒰, (m i).Coprime (n i)) :
    ∃ x y, W.Size ((b + c) • W.infty) x ∧ W.Size ((b + c) • W.infty) y ∧ ∀ᶠ i in τ.𝒰, x i * m i + y i * n i = 1 := by
  have key {m n : ℤ} (p : 0 < m) (q : 0 < n) : IsCoprime m n → ∃ x : ℤ × ℤ, |x.1| ≤ m * n ∧ |x.2| ≤ m * n ∧ x.1 * m + x.2 * n = 1 := fun ⟨x, y, e⟩ => by
    have a := Int.emod_nonneg x q.ne'; have b := Int.emod_lt_of_pos x q
    have e : x % n * m + (y + x / n * m) * n = 1 := by linear_combination e + m * Int.emod_add_mul_ediv x n
    exact ⟨(_, _), abs_le.2 ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩, (abs_le.2 ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩).trans (le_mul_of_one_le_right p.le q), e⟩
  obtain ⟨x, e⟩ := (co.mono fun i c => key (mod_cast h.pos i) (mod_cast k.pos i) c.isCoprime).choice
  exact ⟨_, _, size_of_le (k := (x · |>.1)) (h.mul k).lim (e.mono fun _ e => mod_cast e.1), size_of_le (k := (x · |>.2)) (h.mul k).lim (e.mono fun _ e => mod_cast e.2.1),
    e.mono fun _ e => mod_cast e.2.2⟩

theorem injective (h : Grows m b) : Function.Injective (scalar α W (m ·)) := fun _ _ e => funext fun i =>
  congrFun (Frame.injective_scalar (anyFrame W _) h.adm (by simp [(h.pos _).ne']) (funext fun _ => congrFun e i)) ()

end Grows

theorem EventuallyCoprime.deg_le (h : EventuallyCoprime m b) {T} {Y : L.Sub ι} (bdl : Bdl Y) {y u : L.Map ι α} (o : Ordinary W (D - C)) (hy : y.Mor T fun _ => D) (hu : u.Mor T fun _ => C)
    (e : ∀ w ∈ Y, u w = scalar α W (m ·) (y w)) : deg T Y ≤ deg T (Y ⊓ y.ker) + (ddeg C - b) * rk (y.image Y) := by
  obtain ⟨B, p, mor, same⟩ : ∃ (B : ℝ) (p : L.Map ι α), (p.Mor T fun _ => C + B • W.infty) ∧ ∀ w ∈ Y, p w = y w := by
    obtain ⟨B, z, d, p, l⟩ := o
    obtain ⟨a, a', s, s', one⟩ := h.bezout (W := W) (.pow p 1) ((h.coprime p).mono fun _ c => c.pow_right _)
    have t := s'.mul (.pow d (Width.N τ).ratio_self)
    refine ⟨b + (1 : ℕ) * log d + B, _, (mor_comp (mor_scalar s) hu ?_).add (mor_comp (mor_scalar t) hy ?_), fun w m => ?_⟩
    · rw [add_comm]; exact add_le_add_right (smul_infty_le (by simpa)) _
    · grw [sub_le_iff_le_add.1 l]; exact le_of_eq (by module)
    rw [Lin.Map.add_apply, Lin.Map.comp_apply, e w m, scalar_scalar s.adm h.adm]
    exact (scalar_add (s.adm.mul h.adm) t.adm (by simpa using one) _).trans (scalar_one _)
  obtain ⟨k, large⟩ := Archimedean.arch (2 * b + B) (log_pos one_lt_two)
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  have pow := Grows.pow (τ := τ) two_pos k
  have q := size_of_le (W := W) (k := fun i => (2 ^ (k * τ.N i) / m i : ℕ)) (y := fun i => (2 ^ (k * τ.N i) : ℕ) / m i)
    ((pow.lim.sub h.lim).congr fun i => by rw [log_div (mod_cast (pow.pos i).ne') (mod_cast (h.pos i).ne'), sub_div])
    (.of_forall fun i => by rw [Int.cast_natCast, Nat.abs_cast]; exact Nat.cast_div_le)
  have r := size_of_le (W := W) (k := fun i => (2 ^ (k * τ.N i) % m i : ℕ)) h.lim
    (.of_forall fun i => by rw [Int.cast_natCast, Nat.abs_cast]; exact Nat.cast_le.2 (Nat.mod_lt _ (h.pos i)).le)
  have inv : W.Size _ _ := .pow (2 : Qbar)⁻¹ ((Width.N τ).ratio_mul k (Width.N τ).ratio_self)
  rw [show W.size 2⁻¹ = -(log 2 • (W.infty - W.splitting.div two)) by simpa [two] using (W.size_rat_inv 2).trans (congrArg _ (by simpa [two] using W.size_prime two))] at inv
  obtain ⟨p', mor', same'⟩ : ∃ p : L.Map ι α, (p.Mor T fun _ => C - b • W.infty + (k * log 2) • W.splitting.div two) ∧ ∀ w ∈ Y, p w = y w := by
    refine ⟨_, (mor_comp (mor_scalar (inv.mul q)) hu (le_of_eq (by push_cast; module))).add
      (mor_comp (mor_scalar (inv.mul (r.mono (smul_infty_le (c := k * log 2 - b - B) (by simp at large; linarith))))) mor (le_of_eq (by module))), fun w m => ?_⟩
    rw [Lin.Map.add_apply, Lin.Map.comp_apply, Lin.Map.comp_apply, e w m, same w m, scalar_scalar (inv.mul q).adm h.adm]
    refine (scalar_add ((inv.mul q).adm.mul h.adm) (inv.mul r).adm (.of_forall fun i => ?_) _).trans (scalar_one _)
    rw [mul_assoc, ← mul_add, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod']; simp
  have := (mor.pair mor').exact bdl
  rw [show Y ⊓ (p.pair p').ker = Y ⊓ y.ker by ext; simp +contextual [same, same', funext_iff],
    show (p.pair p').image Y = (y.image Y).map (.pair (1 : Mat α α) 1) by ext; simp; grind, deg_diag _ _ (hy.bundle_image bdl)] at this
  refine this.trans (add_le_add_right ((deg_mono (D' := fun _ => C - b • W.infty) (fun _ z => ?_) _).trans ?_) _)
  · obtain ⟨e, -⟩ | ⟨e, -⟩ := min_eq_iff.1 congr($(W.infty_inf_div two).1 z)
    exacts [min_le_of_left_le (by simp [e]), min_le_of_right_le (by simp [-AllFields.splitting_div, e])]
  simpa [deg_const, mul_comm] using Degrees.ht_nonneg (hy.bundle_image bdl)

variable (W) in
def Poles (g : L.Map α α) (r : ℝ) : Prop := Bdl g.graph ∧ ∃ D, Ordinary W D ∧ -r ≤ deg (Sum.elim 0 fun _ => D) g.graph

theorem mor_fst {T : ι → L.Div} {T' : α → L.Div} : (Lin.Map.ofMat .fst).Mor (Sum.elim T T') T := .ofMat fun k x h => by simpa using h (.inl k) le_rfl
theorem mor_snd {T : ι → L.Div} {T' : α → L.Div} : (Lin.Map.ofMat .snd).Mor (Sum.elim T T') T' := .ofMat fun k x h => by simpa using h (.inr k) le_rfl

namespace Poles
variable {f g g' a a' : L.Map α α}

theorem of_tame : Tame W f → Poles W f 0 | ⟨D, o, h⟩ => ⟨h.bundle_graph₃, D, o, by simp [h.deg_eq]⟩

theorem add : Poles W g r → Poles W g' s → Tame W a → Tame W a' → Poles W (a * g + a' * g') (r + s) := by
  rintro ⟨b, D, o, h⟩ ⟨b', D', o', h'⟩ ⟨E, p, k⟩ ⟨E', p', k'⟩
  let T := Sum.elim (Sum.elim (0 : α → _) fun _ : α => D) (Sum.elim (0 : α → _) fun _ : α => D')
  have u : Lin.Map.Mor _ T 0 := (mor_fst.comp mor_fst).sub (mor_fst.comp mor_snd)
  have v : Lin.Map.Mor _ T _ := (mor_fst.comp mor_fst).pair
    ((mor_comp (E := (E + D) ⊔ (E' + D')) k (mor_snd.comp mor_fst) le_sup_left).add (mor_comp k' (mor_snd.comp mor_snd) le_sup_right))
  have x := Bdl.prod b b'; have y := Bdl.inf x (u.bundle_preimage₂ Bdl.bot)
  obtain ⟨K, I, zero, graph, bdl, le⟩ : ∃ K I, K = ⊥ ∧ I = (a * g + a' * g').graph ∧ Bdl I ∧ _ ≤ deg T K + deg _ I := by
    refine ⟨_, _, bot_unique fun w m => ?_, rel_ext fun x y => ?_, v.bundle_image y, v.exact y⟩
    · simp [Lin.Map.mem_graph, sub_eq_zero, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at m
      obtain ⟨⟨⟨p, q⟩, r⟩, s, -⟩ := m
      rw [s] at p r; rw [← r] at q; simp_all [funext_iff, eq_comm (a := (0 : L.M))]
    rw [Lin.Map.rel_graph, Lin.Sub.Rel, Lin.Map.mem_image]
    refine ⟨fun ⟨w, m⟩ => ?_, fun e => ⟨Sum.elim (Sum.elim x (g x)) (Sum.elim x (g' x)), by simp [Lin.Map.mem_graph, ← e]⟩⟩
    simp [Lin.Map.mem_graph, sub_eq_zero, Sum.elim_eq_iff] at m ⊢; grind
  subst zero graph
  refine ⟨bdl, _, (p.add o).sup (p'.add o'), ?_⟩
  have := u.exact x
  rw [deg_zero, deg_prod _ _ b b'] at this; rw [deg_bot] at le; linarith [Degrees.ht_nonneg (u.bundle_image x)]

theorem quotient (h : Grows m b) : Tame W (scalar α W (m ·) * g) → Poles W g (b * rk g.range) := by
  rintro ⟨D, o, k⟩
  have range : (scalar α W (m ·)).image g.range = g.range :=
    eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun _ x => Lin.Map.mem_preimage.2 (diag_mem (indep_num h.adm _) x)) (Lin.Map.rk_image_eq _ _ h.injective).ge
  have bdl : Bdl g.range := by simpa [Lin.Map.mul_eq_comp, range] using k.bundle_image Bdl.top
  have u := (mor_comp (E := b • W.infty + D) k mor_fst (show D + 0 ≤ _ by rw [add_comm, ← zero_smul ℝ W.infty]; exact add_le_add_left (smul_infty_le h.nonneg) _)).sub (mor_comp (mor_scalar h.size) (mor_snd (T' := fun _ : α => D)) le_rfl)
  have x := Bdl.prod (Bdl.top (ι := α)) bdl
  obtain ⟨K, I, graph, im, isBundleCondition, le⟩ : ∃ K I, K = g.graph ∧ I = g.range ∧ Bdl K ∧ _ ≤ deg _ K + deg _ I := by
    refine ⟨_, _, rel_ext fun x y => ?_, .trans ?_ range, Bdl.inf x (u.bundle_preimage₂ Bdl.bot), u.exact x⟩
    · rw [Lin.Map.rel_graph]; simpa [Lin.Sub.Rel, sub_eq_zero, h.injective.eq_iff] using Exists.intro (p := (g · = y)) x
    ext y; rw [Lin.Map.mem_image, Lin.Map.mem_image]
    refine ⟨fun ⟨w, m, e⟩ => ⟨g (w <| .inl ·) - (w <| .inr ·), sub_mem (by simp) (mem_prod.1 m).2, by simpa using e⟩, fun ⟨w, m, e⟩ => ?_⟩
    obtain ⟨w, -, rfl⟩ := Lin.Map.mem_image.1 m; exact ⟨Sum.elim w 0, mem_prod.2 ⟨trivial, zero_mem _⟩, by simpa using e⟩
  subst graph im
  refine ⟨isBundleCondition, D, o, ?_⟩
  simp [deg_prod _ _ Bdl.top bdl, deg_const] at le; linarith!

theorem le (h : EventuallyCoprime m b) (z : 0 ≤ C) (k : (scalar α W (m ·) * g).Mor 0 fun _ => C) : Poles W g r → (b - ddeg C) * rk g.range ≤ r := by
  rintro ⟨bdl, D, o, l⟩
  have := h.deg_le (T := Sum.elim 0 fun _ => D) bdl (o.mono (sub_le_self D z)) mor_snd (k.comp mor_fst) (by simp +contextual [Lin.Map.mem_graph])
  have y := Bdl.inf bdl (Bdl.comap (f := .snd) Bdl.bot)
  have e := deg_le_map (f := .fst) (D := Sum.elim 0 fun _ => D) (E := 0) (fun k x h => by simpa using h (.inl k) le_rfl) y (by simp +contextual [funext_iff])
  simp only [Lin.Map.ker, Lin.Map.preimage_ofMat, Lin.Map.image_ofMat, ← relImage_top, deg_zero] at this e
  linarith! [Degrees.ht_nonneg (Bdl.map (f := .fst) y)]

end Poles

variable (W) in
def RankMod (m : τ → ℕ) (f : L.Map α α) (r : ℝ) : Prop := ∃ c, Tame W c ∧ rk (f - scalar α W (m ·) * c).range ≤ r

theorem liouville {f : L.Map α α} (t : Tame W f) : ∃ C, ∀ {J : Type} (s : Finset J) (m : J → τ → ℕ) (b : J → ℝ) (r), (∀ j ∈ s, EventuallyCoprime (m j) (b j) ∧ RankMod W (m j) f r) →
    (s : Set J).Pairwise (fun j k => ∀ᶠ i in τ.𝒰, (m j i).Coprime (m k i)) → (∑ j ∈ s, b j) * (rk f.range - r) ≤ C := by
  have ⟨C, _, mor⟩ := t
  refine ⟨ddeg (C ⊔ 0) * rk f.range, fun s m b r h co => ?_⟩
  have rank {m b} (h : Grows m b) (g : L.Map α α) : rk (scalar α W (m ·) * g).range = rk g.range := by
    rw [Lin.Map.range, Lin.Map.mul_eq_comp, Lin.Map.image_comp, Lin.Map.rk_image_eq _ _ h.injective]
  suffices ∃ g, EventuallyCoprime (fun i => ∏ j ∈ s, m j i) (∑ j ∈ s, b j) ∧ scalar α W (fun i => (∏ j ∈ s, m j i : ℕ)) * g = f ∧ Poles W g ((∑ j ∈ s, b j) * r) by
    obtain ⟨g, k, rfl, p⟩ := this
    rw [rank k.1]; linarith [p.le k (C := C ⊔ 0) le_sup_right (mor.mono (by simp) (by simp))]
  induction s using Finset.cons_induction with
  | empty => exact ⟨f, ⟨⟨by simp, by simp⟩, by simp⟩, Lin.Map.ext (by simp [scalar_one]), by simpa using .of_tame t⟩
  | cons j s n ih =>
    obtain ⟨⟨giant, c, tame, small⟩, h⟩ := (Finset.forall_mem_cons ..).1 h
    obtain ⟨g', giant', e', poles⟩ := ih h (co.mono (by simp))
    obtain ⟨g, e⟩ := (Lin.Map.isUnit_iff.2 ⟨giant.injective, (Lin.Map.injective_iff_surjective _ rfl).1 (giant.injective (W := W))⟩).dvd (a := f)
    have p := (Poles.quotient (g := g - c) giant.1 (by rw [mul_sub, ← e, sub_eq_add_neg]; exact t.add (Tame.mul ⟨_, .infty _, mor_scalar giant.size⟩ tame).neg)).add
      (.of_tame tame) (a := 1) (a' := 1) ⟨0, .zero, .one (by simp)⟩ ⟨0, .zero, .one (by simp)⟩
    rw [e, ← mul_sub, rank giant.1] at small
    obtain ⟨x, y, hx, hy, one⟩ := giant'.bezout (W := W) giant.1 ((s.eventually_all.2 fun k m => co (by simp [m]) (by simp) (ne_of_mem_of_not_mem m n)).mono fun _ => .prod_left)
    obtain ⟨bdl, D, o, le⟩ := p.add poles ⟨_, .infty _, mor_scalar hx⟩ ⟨_, .infty _, mor_scalar hy⟩
    simp only [Finset.prod_cons, Finset.sum_cons]
    have all := giant.1.mul giant'.1
    refine ⟨_, ⟨all, fun p => ((giant.coprime p).and (giant'.coprime p)).mono fun _ h => h.1.mul_left h.2⟩, Lin.Map.ext fun w => ?_, bdl, D, o,
      le.trans' (by nlinarith [giant.nonneg])⟩
    rw [← scalar_one (W := W) (f w), ← scalar_add (hx.adm.mul giant'.adm) (hy.adm.mul giant.adm) one]
    nth_rw 1 [e]; rw [← e']
    simp only [one_mul, sub_add_cancel, Lin.Map.mul_apply, Lin.Map.add_apply, map_add, scalar_scalar all.adm hx.adm, scalar_scalar all.adm hy.adm,
      scalar_scalar (hx.adm.mul giant'.adm) giant.adm, scalar_scalar (hy.adm.mul giant.adm) giant'.adm]
    congr! 4 <;> rw [Nat.cast_mul] <;> ring

end GaussianVarieties.Pascal
