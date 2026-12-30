import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.CommutingEndomorphisms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.PowerSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.AtomicFormulas

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d R : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {s w : ℚ≥0} {δ η : ℝ} {E D : Stage F} {c : Lat.Copy E D}
  {g : Point} (full : F.IsFull) (K : Rounding F.first) (K' : Rounding F.second) {V : Finset (Node F s)} {T : Finset Point} {Δ : Finset (EndomorphismTwistData E s)}

theorem exists_strict {p : Finset (EndomorphismTwistData E s) × ℝ → Prop} (h : ∀ᶠ x in strict E s, p x) : ∃ x, 0 < x.2 ∧ p x :=
  (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).prod_inr atTop).and h).exists

theorem sits_inner {I} {f : Still D} (h : (K.both K' E).Def g I) (k : ∀ᶠ n in F.𝒰, IsInner (c.level n) (f n)) :
    Sits g (((f.pow _).pow _).endo.map ((c.both K K').map g I)) ((c.both K K').map g I) := le_of_forall_mul 3 fun η p => by
  obtain ⟨x, z, kept⟩ := exists_strict (eventually_kept h (def_kind K K' h) rfl p)
  obtain ⟨A, near, kept⟩ := kept D c
  replace kept := kept (fun x n => ((f n).app (x.a n)).hom) fun r _ => k.mono fun n k b u e t => .of_eq
    (fun x v => (k _ (e ▸ r.eq n) t _).trans (congrArg u congr($((f n).comm _ b x) v))) (mul_pos z (D.pos n)).le
  have key {W : Stage F} (f : Still W) {J} {N B : W.Sub} (near : gap g J (.principal N ⊔ .principal B) ≤ η) (h : ∀ᶠ n in F.𝒰,
      stray ((f n).app (F.deg g n)).hom ((N n).1 _) ≤ η * W.unit n ∧ stray ((f n).app (F.deg g n)).hom ((B n).1 _) ≤ η * W.unit n) : exc g (f.endo.map J) J ≤ 0 + 3 * η := by
    have := excess_principal_le_of_eventually (g := g) (δ := 2 * η) (N := N ⊔ B) (A := f.endo.pull (N ⊔ B)) (h.mono fun n h => by
      rw [f.pull_apply]; exact (stray_sup ((f n).app _).hom ((N n).1 _) ((B n).1 _)).trans (by linarith [h.1, h.2]))
    rw [← Endo.comap_principal, ← f.power_excess_map_eq_comap] at this
    rw [← principal_sup, gap] at near
    generalize Order.Ideal.principal (N ⊔ B) = M at *
    linarith [excess_triangle₃ g (f.endo.map J) (f.endo.map M) J, excess_triangle₃ g (f.endo.map M) M J, (f.power_excess_map_eq_comap g J _).trans_le (excess_mono₂ le_rfl (f.endo.gc.le_u_l M) g)]
  exact key _ near kept

include full in
theorem val_scalars (R : ℕ) (w : ℚ≥0) (j : ℕ) (n p) :
    X.val F.n₀ p (min j (2 * R) • (w : ℚ) • F.fast.vertex n 1) ≤ (F.deg (Dir.fast.by ((R + 1 : ℕ) * (2 * w))) n).1 p := by
  have : (min j (2 * R) : ℕ) ≤ (2 * (R + 1) : ℝ) := mod_cast (by omega)
  rw [map_nsmul, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (le_max_right 0 _) (Nat.cast_nonneg _)).trans ((mul_le_mul_of_nonneg_right this (le_max_left ..)).trans_eq ?_)
  rw [← deg_fast full]; simp [F.deg_by]; ring

def scalars (W : Stage F) (R : ℕ) (w : ℚ≥0) (j : ℕ) : W.Scalar (Dir.fast.by ((R + 1 : ℕ) * (2 * w))) :=
  ⟨fun n => Lat.unit _ (min j (2 * R) • (w : ℚ) • F.fast.vertex n 1), fun n => unit_mem _ (val_scalars full R w j n)⟩

def Splits.both {π : Still D} {Λ} (h : Splits π Λ R) (w : ℚ≥0) (G : D.Sub) : Bridge (K.both K' D) (R + 1) (Dir.fast.by ((R + 1 : ℕ) * (2 * w))) :=
  ((h.pow _).pow _).bridge (scalars full _ R w) (Scalar.isFixed_monomial _ ⟨_, val_scalars full R w R⟩)
    (fun l h => Subtype.ext <| funext fun n => by simp only [Scalar.mul, scalars, ← unit_add, ← add_smul]; congr 2; omega) (K.isFine_both K' D)
    (fun b => ⟨(side π b).endo, by cases b <;> rfl⟩) (fun l => ⟨move (scalars full D R w (R + l)) (Λ l), rfl⟩) ((G.pow _).pow _)

inductive IsFormal (g : Point) : ∀ {R e}, Bridge (K.both K' D) R e → Prop
  | mk (full : F.IsFull) {π : Still D} {Λ R R' β e G} (h : Splits π Λ R) (w) (u : D.Endo e) (le : R + 1 ≤ R') :
    u.push ⊤ = G → e .slow = 0 → (K.both K' D).Has β → β + e = g → IsFormal g (pad (h.both full K K' w G) le)

namespace TwoSummandSplitting

variable (p : TwoSummandSplitting c R)

theorem splits : Splits (p.port false) p.const R := ⟨fun n a _ => p.idem false n a, p.separate.mono fun _ ⟨z, m, p, k⟩ => ⟨z, m, p, fun a _ => k a⟩⟩

def bridge (w : ℚ≥0) (G : D.Sub) : Bridge (K.both K' D) (R + 1) (Dir.fast.by ((R + 1 : ℕ) * (2 * w))) :=
  p.splits.both full K K' w G

theorem side_eq {m m' n} {a : Deg H} (k : IsConvex a.1) (b) {v : Fin (Mult.q m n) → Fin (Mult.q m' n) → (D.M n).obj a} (h : ∀ i j, c.lim n a a .id (v i j) = v i j) :
    (side ((Still.pow (p.port false) m').pow m) b n).app a v = ((Still.pow (p.port b) m').pow m n).app a v := by
  cases b; exacts [rfl, funext₂ fun i j => sub_eq_of_eq_add ((p.add k _).trans (h i j)).symm]

theorem sits_moved {I} (h : (K.both K' E).Def g I) (G) : letI J := (c.both K K').map g I; letI e := Dir.fast.by ((R + 1 : ℕ) * (2 * w))
    Sits (g + e) ((p.bridge full K K' w G).moved J) ((K.both K' D).span e J) :=
  .sup (.iSup_le (Fin.cases (.of_le (map_le_span (scalars full _ R w R) _)) fun l => .mono (((scalars full _ R w (R + l)).excess_scalar_map_le ..).trans
    (sits_inner K K' h (p.inner_const l))) (map_move ..).le (map_le_span ..))) (.of_le le_rfl)

end TwoSummandSplitting

namespace NearlyCommutingRoof

variable (ρ : NearlyCommutingRoof c R w V T Δ δ)

theorem hom_apply {x n a b t u' v} (u : Shifted (E.M n) t) (e : a + t = b) (k : (c.level n).Takes a b (u.app a b) u') (m : v ∈ (ρ.G x n).1 a) :
    u' v ∈ ((c.hom u).map (ρ.G x n)).1 b := (Shifted.map_apply _ e _).ge ⟨v, m, by
  rw [← (ρ.inside k.source m).1]; exact congr($(((c.level n).takes_hom u k.source k.target e).left.symm.trans k.left) v)⟩

theorem exists_maps (zero : 0 ∈ T) (mem : ∀ r ∈ Δ, r.src ∈ V ∧ r.tgt ∈ V ∧ r.t ∈ T) (l : 3 * δ ≤ η) (b) :
    ∃ S : Maps D s, (∀ (x : V) n, IsSection ((ρ.port b n).app _).hom ((ρ.G x n).1 _) (S x n)) ∧ ∀ r ∈ Δ, r.NearlyCommutes c S η := by
  have (x : Node F s) n : ∃ S, ∀ m, IsSection ((ρ.port b n).app (x.a n)).hom ((ρ.G ⟨x, m⟩ n).1 _) S := by
    by_cases m : x ∈ V
    · obtain ⟨_, _, u, -, -, -, e, -⟩ := ρ.image ⟨x, m⟩
      exact (exists_section _ (G := (ρ.G ⟨x, m⟩ n).1 _) (e ▸ Module.Finite.fg_top.map _)).imp fun _ h _ => h
    · exact ⟨0, (absurd · m)⟩
  choose S h using this
  refine ⟨S, fun x n => h x n x.2, fun r m => (ρ.graph.and ρ.leak).mono fun n ⟨graph, leak⟩ a u e t => ?_⟩
  obtain ⟨p, q, -⟩ := mem r m
  refine ((h _ n p).commute (h _ n q) (fun x v z => (ρ.inner_summand b n _ (e ▸ r.eq n) t _).trans ?_)
    fun x v i => ρ.hom_apply (a := a) (r.u n) ((congrArg (· + _) e.symm).trans (r.eq n)) t (GradedSubmodules.act_mem _ i a x)).mono ?_
  · exact (congrArg u (congr($((ρ.port b n).comm _ a x) v).trans ((congrArg ((D.M n).act _ a x).hom z).trans (map_zero _)))).trans u.map_zero
  · nlinarith [(graph ⟨_, p⟩ 0 zero (r.src.a n) (by simp)).fills b, (graph ⟨_, q⟩ 0 zero (r.tgt.a n) (by simp)).graph b, leak r m p q, D.pos n]

theorem definable_roof {x : V} {t} (l : (K.both K' D).low ≤ t) : (K.both K' D).Def (x.1.g + t) (ρ.bridge full K K' w (ρ.G x)).roof := by
  obtain ⟨β, e, u, p, z, eq, k, -⟩ := ρ.image x
  have := (Family.Def.top (𝒟 := K.both K' D) (g := β + t) fun i => (l i).trans_lt (lt_add_of_pos_left _ (p i))).map (u := (u.pow K'.toMult).pow K.toMult) z (by exact ⟨u, rfl⟩)
  rwa [add_right_comm, eq, ← Order.Ideal.principal_top, Endo.map_principal, ← Sub.pow_top, ← Sub.pow_top, ← Endo.pow_push, ← Endo.pow_push, k] at this

theorem size_growth_le_of_concavity (x : V) (t) {ε : ℚ≥0} (p : 0 < ε) (l : ε < w) (u) : letI b := ρ.bridge full K K' w (ρ.G x); letI Z := ⨆ i, (b.γ i).map (.principal b.G)
    letI g := x.1.g + t + Dir.fast.by ((R + 1 : ℕ) * (2 * w)); ε * Part.size Z (g + Dir.fast.by u) ≤ (ε + u) * Part.size Z g := by
  obtain ⟨β, e, v, q, z, eq, k, fast⟩ := ρ.image x
  obtain ⟨β, pos, rfl⟩ : ∃ g : Point, g.Pos ∧ g + Dir.fast.by ε = β :=
    have l i : Dir.fast.by ε i < β i := by cases i <;> simp [q _, fast, l]
    ⟨β - Dir.fast.by ε, fun i => tsub_pos_of_lt (l i), funext fun i => tsub_add_cancel_of_le (l i).le⟩
  have gen := Generates.map ⟨.top (pos.add t), sits_top (pos.add t)⟩ ((v.pow K'.toMult).pow K.toMult) z
  rw [← Order.Ideal.principal_top, Endo.map_principal, ← Sub.pow_top, ← Sub.pow_top, ← Endo.pow_push, ← Endo.pow_push, k] at gen
  have key {W : Stage F} {Z : W.Part} {g g'} (h : Generates g Z) (e : g + Dir.fast.by ε = g') : ε * Z.size (g' + Dir.fast.by u) ≤ (ε + u) * Z.size g' := by
    have same t := le_antisymm (size_mono _ (span_le t Z)) (h.2 t).size_le
    simpa only [same, zero_add, ← e, add_assoc, ← Pi.single_add] using mul_size_le h.1 0 p u
  exact key (Generates.iSup fun i => gen.map ((ρ.bridge full K K' w (ρ.G x)).γ i) (by simp)) (by rw [← eq]; abel)

theorem sits_top (x : V) (p : (K.both K' E).Has g) : letI G : (K.on (K'.on D)).Part := .principal (((ρ.G x).pow _).pow _)
    Sits g G ((c.both K K').map g ⊤) ∧ G.size g ≤ Part.size (⊤ : (K.on (K'.on E)).Part) g := by
  have m := c.maps_both K K'
  have top := Copy.Tracks.principal (Copy.Holds.top (c := (c.pow K'.toMult).pow K.toMult) p.pos)
  rw [Order.Ideal.principal_top (P := (K.on (K'.on E)).Sub)] at top
  suffices s : Sits g _ _ from ⟨.trans (s.mono le_rfl le_sup_left) (gap_eq_zero.1 (m.gap_map (.top p) top)).2, s.size_le.trans (top.size m.corner).le⟩
  rw [Endo.map_principal]
  refine excess_principal_le_of_eventually (.of_forall fun n => (relLength_eq_zero_of_le fun v m => ?_).trans_le (zero_mul _).ge)
  exact (Shifted.map_apply _ (show F.deg g n + F.deg 0 n = _ by simp) _).ge ⟨v, trivial, funext₂ fun i j =>
    congr($(c.isCorner.app (F.convex_deg g n)) (v i j)).trans (ρ.inside (F.convex_deg ..) (m i trivial j trivial)).1⟩

variable (scale : ∀ n, Fintype.card (Fin (K.q n)) * (Fintype.card (Fin (K'.q n)) * (δ * D.unit n)) ≤ η * (K.on (K'.on D)).unit n)
  {x y : V} (graph : ∀ᶠ n in F.𝒰, ρ.IsGraph w (ρ.G x) n (F.deg g n) (δ * D.unit n))
include scale graph

set_option maxHeartbeats 1000000 in
theorem size_moves : letI b := ρ.bridge full K K' w (ρ.G x)
    Part.size (⨆ i, (b.γ i).map (.principal b.G)) (g + Dir.fast.by ((R + 1 : ℕ) * (2 * w))) ≤ Part.size (.principal b.G) g + η := by
  let b := ρ.bridge full K K' w (ρ.G x)
  refine (size_mono _ (iSup_le fun i => ((b.γ i).map_principal b.G).trans_le (Order.Ideal.principal_le_iff.2
    (Order.Ideal.mem_principal.2 (Finset.le_sup (f := fun i => (b.γ i).push b.G) (Finset.mem_univ i)))))).trans ?_
  simp only [Sub.size_principal]
  refine le_of_tendsto_of_tendsto (Sub.tendsto_size ..) ((Sub.tendsto_size ..).add_const η) (graph.mono fun n h => ?_)
  obtain ⟨U, l, m⟩ := h.sum
  have := finite_row (K.on (K'.on D)) n
  have pow {a} (U : Submodule _ ((D.M n).obj a)) := (excess_pi_const (Fin (K.q n)) _ _).trans (congrArg _ (excess_pi_const (K := (D.Y n).C) (Fin (K'.q n)) U ⊥))
  simp only [Submodule.pi_univ_bot] at pow
  beta_reduce; rw [term_eq, term_eq, div_add' _ _ _ (Stage.pos ..).ne', div_le_div_iff_of_pos_right (Stage.pos ..), F.deg_add]
  refine le_trans (relLength_mono₂ ?_ le_rfl) ((pow U).trans_le (le_trans (by rw [← mul_add, ← mul_add]; gcongr) (add_le_add (pow ((ρ.G x n).1 (F.deg g n))).ge (scale n))))
  refine Finset.sup_induction (p := fun N : (K.on (K'.on D)).Sub => (N n).1 _ ≤ _) bot_le (fun _ p _ q => sup_le p q) fun i _ => ?_
  have key (l : Fin (R + 1)) : min (R + l.1) (2 * R) = R + l.1 := by omega
  induction i using Fin.cases with
  | zero =>
    refine (Shifted.map_apply _ rfl _).trans_le (Submodule.map_le_iff_le_comap.2 fun v k i _ j _ => ?_)
    have := m 0 _ (k i trivial j trivial)
    rwa [← key, Fin.val_zero, (ρ.inside (F.convex_deg g n) (k i trivial j trivial)).2] at this
  | succ l =>
    refine (Endo.push_comp ((Still.pow (ρ.const l) _).pow _).endo (scalars full _ R w (R + l)).endo b.G).le n _ |>.trans ((Shifted.map_apply _ rfl _).trans_le ?_)
    rw [Still.push_apply]; rintro _ ⟨_, ⟨v, k, rfl⟩, rfl⟩ i - j -
    have := m l _ (k i trivial j trivial)
    rwa [← key] at this

set_option maxHeartbeats 1000000 in
theorem fills (graph' : ∀ᶠ n in F.𝒰, ρ.IsGraph w (ρ.G y) n (F.deg g n) (δ * D.unit n))
    (leak : ∀ᶠ n in F.𝒰, xs ((ρ.G x n).1 (F.deg g n)) ((ρ.G y n).1 _) ≤ δ * D.unit n) {i A} {S : ∀ n, Module.End (D.Y n).Cᵐᵒᵖ ((D.M n).obj (F.deg g n))}
    (sec : ∀ n, IsSection ((ρ.port i n).app _).hom ((ρ.G y n).1 _) (S n)) {N} (eq : ((c.corner.pow K'.toMult).pow K.toMult).push A = N) (kept : ∀ᶠ n in F.𝒰,
      letI T := ((S n).compLeft (Fin (K'.q n))).compLeft (Fin (K.q n))
      stray T ((N n).1 _) ≤ η * (K.on (K'.on D)).unit n ∧ stray T (((K.both K' D).base n).1 _) ≤ η * (K.on (K'.on D)).unit n) : letI b := ρ.bridge full K K' w (ρ.G x)
    exc g ((b.π i).map (.principal N)) ((b.π i).map (.principal b.G ⊓ .principal N)) ≤ 5 * η ∧
      exc g (.principal b.G ⊓ (b.π i).comap (K.both K' D).bot) (K.both K' D).bot ≤ 5 * η := by
  have key {W : Stage F} (f π : Still W) {G G' N B : W.Sub} (h : ∀ᶠ n in F.𝒰, ∃ S δ, δ ≤ η * W.unit n ∧ Close ((π n).app (F.deg g n)).hom S ((G n).1 _) ((G' n).1 _) δ ∧
      stray S ((N n).1 _) ≤ η * W.unit n ∧ stray S ((B n).1 _) ≤ η * W.unit n) (same : ∀ n v, v ∈ (N n).1 (F.deg g n) ∨ v ∈ (G n).1 _ → (f n).app _ v = (π n).app _ v) :
      exc g (f.endo.map (.principal N)) (f.endo.map (.principal G ⊓ .principal N)) ≤ 5 * η ∧ exc g (.principal G ⊓ f.endo.comap (.principal B)) (.principal B) ≤ 5 * η := by
    simp only [← principal_inf, Endo.map_principal, Endo.comap_principal]
    constructor <;> refine excess_principal_le_of_eventually (h.mono fun n ⟨S, δ, l, k, p, q⟩ => ?_)
    · rw [f.push_apply, f.push_apply]
      refine le_trans ?_ ((k.fills ((N n).1 _)).trans (by linarith))
      exact relLength_mono₂ (fun _ ⟨v, m, e⟩ => ⟨v, m, (same n v (.inl m)).symm.trans e⟩) fun _ ⟨v, m, e⟩ => ⟨v, m, (same n v (.inl m.2)).trans e⟩
    · refine le_trans ?_ ((k.graph ((B n).1 _)).trans (by linarith))
      exact relLength_mono₂ (fun v m => ⟨m.1, (same n v (.inr m.1)).subst (motive := (· ∈ (B n).1 _)) ((f.pull_apply ..).le m.2)⟩) le_rfl
  refine key (side ((Still.pow (ρ.port false) _).pow _) i) ((Still.pow (ρ.port i) _).pow _) (G' := ((ρ.G y).pow _).pow _) ?_ fun n v m => ρ.side_eq (F.convex_deg g n) i fun j k => ?_
  · filter_upwards [graph, graph', leak, kept] with n p q l k
    exact ⟨_, _, scale n, (Close.pow ⟨sec n, ρ.idem i n _, p.fills i, q.fills i, q.graph i, l⟩ _).pow _, k⟩
  have z := F.convex_deg g n
  obtain m | m := m
  · subst eq
    obtain ⟨u, -, rfl⟩ := (Shifted.map_apply _ (show F.deg g n + F.deg 0 n = _ by simp) _).le m
    change c.lim _ _ _ _ ((c.corner.u n).app _ _ _) = (c.corner.u n).app _ _ _
    rw [c.isCorner.app z]; exact congr($(c.comp z z .id .id) (u j k)).symm
  · exact (ρ.inside z (m j trivial k trivial)).1

end NearlyCommutingRoof

include full in
set_option maxHeartbeats 2000000 in
theorem _root_.FormsAsCovers.Summit.Products.Lat.hasBridges (roofs : HasRoofs X F.n₀) : HasBridges F K K' Lat.Copy.IsThin (IsFormal K K') := fun E κ _ g I h calm same η _ => by
  classical
  obtain ⟨η, pos, rfl⟩ : ∃ δ > 0, 4 * (5 * δ) = η := ⟨η / 20, by positivity, by ring⟩
  obtain ⟨g₀, p, root⟩ : ∃ g₀ : Point, g₀.Pos ∧ ∀ k, ∃ t, IsFlat t ∧ (K.both K' E).low ≤ t ∧ g₀ + t = g k := by
    obtain _ | ⟨⟨l⟩⟩ := isEmpty_or_nonempty κ
    · exact ⟨1, fun _ => one_pos, isEmptyElim⟩
    obtain ⟨μ, p, small⟩ := (eventually_all.2 fun k => eventually_all.2 fun i => eventually_lt_nhds (tsub_pos_of_lt ((h k).has i))).exists_gt
    simp only [lt_tsub_iff_right] at small
    refine ⟨fun i => if i = .one ∨ i = .two then μ else g l i, fun i => by dsimp only; split; exacts [p, (h l).has.pos i], fun k =>
      ⟨fun i => if i = .one ∨ i = .two then g k i - μ else 0, fun i a b => by simp [a, b], fun i => ?_, funext fun i => ?_⟩⟩ <;> dsimp only [Pi.add_apply] <;> split_ifs with e
    exacts [le_tsub_of_add_le_left (small k i).le, by simp [Rounding.both, not_or.1 e], add_tsub_cancel_of_le (le_self_add.trans (small k i).le),
      (add_zero _).trans (same l k i (not_or.1 e).1 (not_or.1 e).2)]
  choose t flat low eq using root
  have slow k : g k .slow = g₀ .slow := by simp [← eq k, flat k .slow]
  let x : Node F _ := .of p rfl
  let r k : EndomorphismTwistData E (g₀ .slow) := ⟨x, .of (h k).has.pos (slow k), t k, flat k, 0, fun _ => .central _ _ 1, fun n => by simp [x, ← F.deg_add, eq]⟩
  obtain ⟨⟨Δ₀, γ⟩, γ0, kept⟩ := exists_strict (eventually_all.2 fun k => eventually_kept (h k) (def_kind K K' (h k)) (slow k) pos)
  obtain ⟨Δ, sub, mem⟩ : ∃ Δ, Δ₀ ⊆ Δ ∧ ∀ k, r k ∈ Δ := ⟨Δ₀ ∪ .image r .univ, by simp⟩
  obtain ⟨V, T, root, zero, flats, all⟩ : ∃ (V : Finset (Node F (g₀ .slow))) (T : Finset Point), x ∈ V ∧ 0 ∈ T ∧ (∀ t ∈ T, IsFlat t) ∧ ∀ r ∈ Δ, r.src ∈ V ∧ r.tgt ∈ V ∧ r.t ∈ T :=
    ⟨insert x (Δ.image (·.src) ∪ Δ.image (·.tgt)), insert 0 (Δ.image EndomorphismTwistData.t), by simp, by simp,
      (Finset.forall_mem_insert ..).2 ⟨fun _ _ _ => rfl, Finset.forall_mem_image.2 fun r _ => by exact r.flat⟩,
      fun r m => by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]; exact ⟨.inr (.inl ⟨r, m, rfl⟩), .inr (.inr ⟨r, m, rfl⟩), .inr ⟨r, m, rfl⟩⟩⟩
  obtain ⟨A, a⟩ := K.le
  obtain ⟨B, b⟩ := K'.le
  obtain ⟨δ, δ0, δγ, δη⟩ := ((eventually_mul_lt 3 γ0).and (eventually_mul_lt (A * B) pos)).exists_gt
  obtain ⟨R, roofed⟩ := exists_roofed (η := δ) roofs full E (p _) V flats all (mod_cast δ0)
  obtain ⟨N, N0, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_gt_atTop (Part.size (⊤ : (K.on (K'.on E)).Part) (g k) + η))).exists
  obtain ⟨R', count⟩ : ∃ R', R' = 4 * N * (R + 1) := ⟨_, rfl⟩
  have le : R + 1 ≤ R' := by nlinarith
  refine ⟨R', by nlinarith, fun τ τ0 => ?_⟩
  have lim (c : ℚ≥0) := (continuous_const_mul c).tendsto' 0 0 (mul_zero c)
  have five : 0 < 5 * η := by positivity
  choose v v0 injective using fun k => eventually_iff_le.1 (eventually_injective K K' (h k).has five)
  refine (eventually_iff_le.1 <| ((lim (2 * N)).eventually roofed).and <| eventually_all.2 fun k => ((lim (4 * R')).eventually (eventually_steady K K' (h k) (calm k) τ0)).and <|
    ((lim R').eventually (eventually_steady K K' (h k) (calm k) five)).and ((lim (R' + 1)).eventually_le_const (v0 k))).imp fun u₀ => .imp_right fun small u u0 l => ?_
  obtain ⟨w, hw⟩ : ∃ w, 2 * N * u = w := ⟨_, rfl⟩
  have unit : R' * u = (R + 1 : ℕ) * (2 * w) := by rw [← hw, count]; push_cast; ring
  obtain ⟨roofed, small⟩ := small _ l
  rw [add_one_mul, unit] at small; rw [unit]; rw [hw] at roofed
  obtain ⟨D, c, ⟨ρ⟩⟩ := roofed (by rw [← hw]; positivity)
  have scale n : Fintype.card (Fin (K.q n)) * (Fintype.card (Fin (K'.q n)) * (δ * D.unit n)) ≤ η * (K.on (K'.on D)).unit n := by
    have := K.pos n; have := K'.pos n; have := D.pos n; have := (Nat.cast_nonneg _).trans (a n)
    simp only [Fintype.card_fin]; grw [a n, b n, ← δη]; linarith
  refine ⟨D, c, pad (ρ.bridge full K K' w (ρ.G ⟨x, root⟩)) le, ρ.thin, fun k => ?_⟩
  have moved := ρ.sits_moved (w := w) full K K' (h k) (ρ.G ⟨x, root⟩)
  refine ⟨?_, by rwa [moved_pad], ?_, (small k).1 D c ρ.thin, fun v _ => le_trans ?_ τ0.le⟩
  · obtain ⟨β, e, v, p, z, sum, image, -⟩ := ρ.image ⟨x, root⟩
    exact .mk full (β := β + t k) ρ.splits w v le image z (fun i => (low k i).trans_lt (lt_add_of_pos_left _ (p i))) (by rw [add_right_comm, sum]; exact eq k)
  · have graph := ρ.graph.mono fun n h => h ⟨x, root⟩ _ (all _ (mem k)).2.2 (F.deg (g k) n) (by simp [x, r, ← F.deg_add, eq])
    obtain ⟨A, near, kept⟩ := kept k D c
    choose S sec met using ρ.exists_maps zero all δγ.le
    have key i := ρ.fills full K K' scale graph (y := ⟨_, (all _ (mem k)).2.1⟩) (ρ.graph.mono fun n h => h _ 0 zero _ (by simp [r]))
      (ρ.leak.mono fun n h => le_trans (relLength_mono₂ (fun v m => ρ.hom_apply (u' := .id) ((r k).u n) (add_zero _) ⟨F.convex_deg .., F.convex_deg .., by simp [r], by simp [r]⟩ m) le_rfl)
        (h _ (mem k) root _)) (sec i ⟨_, (all _ (mem k)).2.1⟩) rfl (kept (S i) fun r m => met i r (sub m))
    let b := ρ.bridge full K K' w (ρ.G ⟨x, root⟩)
    have port {I} (h : (K.both K' E).Def (g k) I) := sits_inner K K' h (.of_forall (ρ.inner_summand false))
    obtain ⟨inside, size⟩ := ρ.sits_top K K' ⟨x, root⟩ (h k).has
    refine respects b le (K.isFine_both ..) (eq k ▸ ρ.definable_roof full K K' (x := ⟨x, root⟩) (low k)) (fun _ => Still.power_excess_map_eq_comap _) (port (h k))
      ((moved.excess_le_excess₂ (.of_le le_rfl)).trans (((small k).2.1 D c ρ.thin).onto b.x le_rfl b.fixed)) (near.trans (by linarith only [pos])) (key · |>.1) (key · |>.2) ?_
    intro y short e sum
    replace short : y ≤ u := le_of_mul_le_mul_left (a := (R' : ℚ≥0)) (short.trans (unit ▸ le_rfl)) (Nat.cast_pos.2 (by omega))
    refine ⟨?_, ?_⟩
    · have two := ρ.size_growth_le_of_concavity full K K' ⟨x, root⟩ (t k) (ε := N * u) (by positivity) (by rw [← hw, mul_assoc]; exact lt_two_mul_self (by positivity)) y
      rw [show x.g + t k = g k from eq k, add_assoc (g k), sum] at two
      have last {a b c : ℝ} (p : (N * u : ℚ≥0) * a ≤ ((N * u : ℚ≥0) + y) * b) (q : b ≤ c + η) (r : c + η ≤ N * η) : a ≤ c + 5 * η := by
        have : (y : ℝ) * (c + η) ≤ u * (N * η) := by grw [r]; gcongr
        grw [q] at p; push_cast at p
        exact le_of_mul_le_mul_left (a := (N * u : ℝ)) (by linarith only [p, this, show (0 : ℝ) ≤ u * (N * η) by positivity]) (by positivity)
      exact last two (ρ.size_moves full K K' scale graph) ((add_le_add size le_rfl).trans (big k).le)
    obtain rfl := (Pi.single_add ..).trans sum
    refine fun z unit => (injective k _ ((add_le_add le_rfl short).trans (small k).2.2) D c ρ.thin z unit).imp (· _) fun ker i => ker _ ?_
    refine .trans ((Still.power_excess_map_eq_comap _ _ _ _).trans_le (inside.mono le_rfl ((b.π i).gc.le_u_l _))) ?_
    cases i; exacts [port (.top (h k).has), ((Sits.of_le le_rfl).sup_le (port (.top (h k).has))).mono (b.other true _) le_rfl]
  · rw [moved_pad, Dir.by.eq_1 _ (_ + v), Pi.single_add, ← add_assoc]
    exact (moved.span _).mono le_rfl ((span_sup ..).trans_le (sup_le_sup (span_span ..) (span_le ..)))

end FormsAsCovers.Summit.Products.Bridges
