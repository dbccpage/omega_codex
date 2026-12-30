import Gln.GaussianModel.Varieties.Jets.ChainSummands

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Function CategoryTheory Filter

variable {k : Type} [CommRing k] {X : Variety k} {S : Blocks} [e : Embedded X S] {a : ℕ}

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)
local notation "e₂" => Embedded.prod (e := e) (e' := e)

def Size.toJet (z : Size S) (a : ℕ) (E : (X.prod X).Mod) : middle (a • e.unit z.u) E ⟶ (z.jet X a).obj E :=
  (outer X X).pushMap (Mod.twistMap (Mod.toQuot ((X.snd (X.prod X)).pull E) _) _)

def Sizes.model (z : Sizes S) (m : (z.nth 0).Middle X a) : ∀ l, Σ E : (X.prod X).Mod, E →ₗ[(X.prod X).A] (Fin l → m.β) → (X.prod X).A
  | 0 => ⟨((X.prod X).O.sub (e.thick (z.t 0))).twist (a • e.unit z.u, a • e.unit z.u), .pi fun _ => Submodule.subtype _⟩
  | l + 1 => ⟨Mod.ker ((z.nth (l + 1)).toJet a (z.model m l).1), unfold m.basis (z.model m l).2 ∘ₗ Submodule.subtype _⟩

theorem Large.short_thick (h : Large X a) (z : Size S) : (e₂).Short (Mod.twistMap ((X.prod X).O.incl (e.thick z.t)) (a • e.unit z.u, a • e.unit z.u))
    (Mod.twistMap ((X.prod X).O.toQuot (e.thick z.t)) _) :=
  .of (Embedded.goodFrom_twist.2 ((h.line z).up (zero_mem _) (add_comm ..))) (Embedded.goodFrom_twist.2 ((h.thick z).up (zero_mem _) (add_comm ..)))
    (fun m => (Submodule.Quotient.mk_eq_zero _).2 m.2) fun _ _ =>
      ⟨fun _ _ z => Subtype.ext z, fun m _ z => ⟨⟨m, (Submodule.Quotient.mk_eq_zero _).1 z⟩, rfl⟩, fun m _ => Submodule.mkQ_surjective _ m⟩

theorem Frame.stab {I : Ideal (X.prod X).A} [(X.prod X).Homog I] {r g h w} (f : Frame X I (r + g) h w) (c : h - g ∈ e.cone) :
    Stab e w (row (((X.prod X).O.quot I).twist (g, g)) r) := by
  refine stab_push _ snd_injective _ (fun i => QuotientAddGroup.lift _ (f.D i).hom (f.kills i)) (fun i => Submodule.mkQ I (f.v i))
    (fun i x => (Submodule.mkQ_surjective I).forall.2 ((f.D i).map_mul x)) (fun _ => c) (fun i => Mod.mk_mem (M := (X.prod X).O) I <|
      Mod.mem_of_eq _ (f.v_mem i) (Prod.ext (show r + g = 0 + r + g by abel) (show h = h - g + 0 + g by abel))) ?_
  rintro d - _ ⟨ξ, m, rfl⟩
  refine ((map_sum (Submodule.mkQ I) (fun i => 𝔶 ((f.D i).hom ξ) * f.v i) _).symm).trans ((Submodule.Quotient.eq I (x := 𝔶 w * ξ)).2 ?_).symm
  refine box_deg_induction m (fun x m y _ => ?_) fun _ _ a b => by convert add_mem a b using 1; simp only [map_add, add_mul, sum_add_distrib]; ring
  convert I.mul_mem_left (𝔶 y) (f.sum x (X.O.mem_of_eq m (show 0 + r + g = r + g by abel))) using 1
  simp only [FirstVariableOperator.map_mul]
  simp only [map_mul, mul_sub, mul_sum, mul_assoc]; ring

variable [base : Base X]

theorem Large.short (h : Large X a) (z : Size S) {E : (X.prod X).Mod} [Module.Finite (X.prod X).A E] (good : (e₂).GoodFrom E 0) :
    (e₂).Short (Mod.incl _ (z.toJet a E).hom.ker) (z.toJet a E) :=
  .of ((h.pull z good).push _ outer_cone) ((h.lift z good).push _ outer_cone) (fun m => m.2) fun _ _ =>
    ⟨fun _ _ z => Subtype.ext z, fun m _ z => ⟨⟨m, z⟩, rfl⟩, fun m _ => (outer X X).pushMap_surjective (Submodule.mkQ_surjective _) m⟩

theorem Large.next (h : Large X a) (z : Sizes S) (m : (z.nth 0).Middle X a) {l d} {E : (X.prod X).Mod} [Module.Finite (X.prod X).A E] (good : (e₂).GoodFrom E 0)
    {ν : E →ₗ[(X.prod X).A] (Fin l → m.β) → (X.prod X).A} (M : Model (fun i => e.thick (z.t i)) m.basis d ν) :
    Model (E := Mod.ker ((z.nth (l + 1)).toJet a E)) (fun i => e.thick (z.t i)) m.basis (a • e.unit z.u + d) (unfold m.basis ν ∘ₗ Submodule.subtype _) := by
  let u := a • e.unit z.u
  let N := ((X.snd (X.prod X)).pull E).twist (u, u, u)
  have D (g : X.G × X.G) : (outer X X).deg g + (u, u, u) = (g.1 + u, u, g.2 + u) := by rw [outer_deg]; exact Prod.ext rfl (Prod.ext (zero_add u) rfl)
  have deg {g ξ} (k : ξ ∈ (middle u E).deg g) := ((X.snd _).pull E).mem_of_eq ((outer X X).fromPush_mem (N := N) k) (D g)
  have ker (ξ) : (z.nth (l + 1)).toJet a E ξ = 0 ↔
      (outer X X).fromPush N ξ ∈ (e.thick (z.t (l + 1))).map (cross (X.fst X)).ring • (⊤ : Submodule (X.prod (X.prod X)).A ((X.snd _).pull E)) := by
    rw [← ((outer X X).fromPush_injective ((z.nth (l + 1)).lift X a |>.obj E) outer_injective).eq_iff' (map_zero _)]
    exact ((outer X X).fromPush_pushMap ..).congr_left.trans (Submodule.Quotient.mk_eq_zero _)
  have mem {g : X.G × X.G} {ξ} (k : ξ ∈ (middle u E).deg g) (w) : spread m.basis ν ((outer X X).fromPush N ξ) w ∈ (X.prod X).deg (g.1 + u, g.2 + (u + d)) :=
    pull_induction (deg k) (fun x a _ b => by rw [spread_apply, ← add_assoc]; exact box_mem a (evalFst_mem _ (M.mem b _))) fun _ _ a b => by rw [map_add]; exact add_mem a b
  have inj := (Mod.injective_iff (M := middle u E) (N := .pi fun _ => (X.prod X).O.twist (u, u + d)) ⟨unfold m.basis ν, fun k => Mod.mem_pi.2 (mem k)⟩).2
    fun g ξ k q => (outer X X).fromPush_injective N outer_injective ((M.eq_zero (deg k) q).trans (map_zero _).symm)
  refine ⟨fun ξ q => Subtype.ext (inj (q.trans (map_zero _).symm)), fun k => mem k, fun {g f} c₁ c₂ hf =>
    (M.isChain (g := g.1 + u) (e.smul_mem_cone ..) (add_mem c₂ (e.smul_mem_cone a z.u)) ?_ (by rwa [add_assoc])).trans ⟨?_, ?_⟩⟩
  · exact D g ▸ Mod.good_twist.1 ((h.lift (z.nth (l + 1)) good).at (by rw [sub_zero]; exact outer_cone g (e.mem_cone_prod.2 ⟨c₁, c₂⟩)))
  · rintro ⟨ξ, k, null, q⟩
    obtain ⟨ξ, k, rfl⟩ := ((outer X X).bijOn_fromPush N g).surjOn (((X.snd _).pull E).mem_of_eq k (D g).symm)
    exact ⟨⟨ξ, (ker ξ).2 null⟩, ‹_›, q⟩
  · exact fun ⟨ξ, k, q⟩ => ⟨_, deg k, (ker _).1 ξ.2, q⟩

theorem Large.model (h : Large X a) (z : Sizes S) (m : (z.nth 0).Middle X a) (l : ℕ) : Module.Finite (X.prod X).A (z.model m l).1 ∧ (e₂).GoodFrom (z.model m l).1 0 ∧
    Model (fun i => e.thick (z.t i)) m.basis ((l + 1) • a • e.unit z.u) (z.model m l).2 := by
  have := base.noetherian
  induction l with
  | zero =>
    rw [zero_add, one_smul]
    exact ⟨inferInstanceAs (Module.Finite _ (e.thick (z.t 0))), (h.short_thick (z.nth 0)).left, fun _ q => Subtype.ext (congrFun q default), fun k _ => k,
      fun {_ f} _ _ k => ⟨fun c => ⟨⟨_, c default⟩, k default, funext fun w => congrArg f (Subsingleton.elim default w)⟩, fun ⟨m, _, q⟩ _ => q ▸ m.2⟩⟩
  | succ l ih =>
    obtain ⟨_, good, M⟩ := ih
    have := finite_outer (((X.snd (X.prod X)).pull (z.model m l).1).twist (a • e.unit z.u, a • e.unit z.u, a • e.unit z.u))
    rw [succ_nsmul']
    exact ⟨inferInstanceAs (Module.Finite _ ((z.nth (l + 1)).toJet a (z.model m l).1).hom.ker), (h.short _ good).left, h.next z m good M⟩

theorem Large.step (h : Large X a) (z : Sizes S) (m : (z.nth 0).Middle X a) (l : ℕ) :
    (e₂).Short (E := (z.model m (l + 1)).1) (Mod.incl _ _) ((z.nth (l + 1)).toJet a (z.model m l).1) :=
  have ⟨_, good, _⟩ := h.model z m l; h.short _ good

set_option maxHeartbeats 600000

include base in
theorem coords_line (W : Type) [Inhabited W] {g s} (m : s ∈ X.deg g) (r) : Coords e (X.snd X) 𝔶 ((X.prod X).O.twist (g, g)) (fun x (_ : W) => x) (r, 0) s := by
  obtain ⟨γ, ⟨B⟩⟩ := nonempty_basis X (r + g)
  have mem (p) : 𝔶 s * 𝔵 (B p) ∈ (X.prod X).deg (0 + r + g, 0 + 0 + g) := by simpa only [zero_add] using box_mem (B p).2 m
  have sum (d) (ξ : (X.prod X).A) (k : ξ ∈ (X.prod X).deg (0 + r + g, d)) : ∑ p, 𝔶 (evalFst (coord B p) ξ) * (𝔶 s * 𝔵 (B p)) = 𝔶 s * ξ := by
    rw [zero_add] at k
    rw [sum_congr rfl fun p _ => mul_left_comm _ (𝔶 s) _, ← mul_sum, sum_evalFst B k]
  let ψ (p) : (W → (X.prod X).A) →+ X.A := (evalFst (coord B p)).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ => (X.prod X).A) default)
  refine ⟨γ, ψ, fun p => (𝔶 s * 𝔵 (B p) : (X.prod X).A), fun p c x => ?_, fun p => ⟨0, zero_mem _, ?_⟩, fun d _ ξ k => ?_⟩
  exacts [evalFst_snd (coord B p) c (x default), mem p, sum (d + 0 + g) ξ k]

theorem Large.coords (h : Large X a) {z : Sizes S} {m : (z.nth 0).Middle X a} {l} {V : Variety k} {T} {ε : Embedded V T} {f : Map (X.prod X) V} {ρ δ x w}
    (c : Coords ε f ρ (middle (a • e.unit z.u) (z.model m l).1) (unfold m.basis (z.model m l).2) δ x) (inj : Injective f.deg)
    (pos : ∀ g ∈ ε.cone, f.deg g ∈ (e₂).cone) (d : δ ∈ (e₂).cone) (stab : Stab ε w (f.push ((((z.nth (l + 1)).jet X a).obj (z.model m l).1).twist δ))) :
    Coords ε f ρ (z.model m (l + 1)).1 (z.model m (l + 1)).2 δ (x * w) := by
  have := c.ker (h.step z m l) inj pos d (Submodule.injective_subtype _) stab
  exact this

variable (X)

theorem eventually_model_rows : ∀ᶠ a in atTop, ∀ l r : ℕ, ∀ᶠ c in atTop, ∀ (z : Sizes S) (m : (z.nth 0).Middle X a) j,
    Coords e (X.snd X) 𝔶 (z.model m l).1 (z.model m l).2 (r • e.unit z.u, 0) ((e.axes z.u).val j ^ c) := by
  obtain ⟨c₀, C, frame⟩ := exists_frame X
  filter_upwards [eventually_large X, eventually_size c₀, eventually_rows X] with a large le rows l
  have cone (r : ℕ) (u) : (r • e.unit u, 0) ∈ (e₂).cone := e.mem_cone_prod.2 ⟨e.smul_mem_cone .., zero_mem _⟩
  induction l with intro r
  | zero =>
    refine eventually_atTop.2 ⟨a + (C * (r + a) + a) * 2, fun c l z m j => ?_⟩
    obtain ⟨f⟩ := frame (z.t 0) (r • z.u + a • z.u) ((C * (r + a) + a) • z.u) ((le (z.nth 0)).trans le_add_self)
      (le_self_add (b := a • z.u) |>.trans_eq (by module)) (S.axis j)
    rw [e.unit_plus, e.unit_times, e.unit_times, e.unit_times, mon_smul, ← axes_val, ← pow_mul] at f
    have := (coords_line (Fin 0 → m.β) (X.pow_mem ((e.axes z.u).mem j) a) (r • e.unit z.u)).ker (large.short_thick (z.nth 0)) snd_injective snd_cone (cone ..)
      Subtype.val_injective (f.stab (by simp [add_smul]))
    exact this.of_dvd (by rw [← pow_add]; exact pow_dvd_pow _ l)
  | succ l ih =>
    obtain ⟨B, rows⟩ := rows r
    obtain ⟨c, all, one⟩ := (((range (B + 1)).eventually_all.2 fun b _ => ih b).and (ih a)).exists
    obtain ⟨c', rows⟩ := rows (B + c)
    refine eventually_atTop.2 ⟨a + c + c', fun d k z m j => ?_⟩
    obtain ⟨_, good, M⟩ := large.model z m l
    refine (large.coords (M.rows (e.smul_mem_cone a z.u) (one z m j) (X.pow_mem ((e.axes z.u).mem j) a) (r • e.unit z.u)) snd_injective snd_cone (cone r z.u)
      (rows (z.nth (l + 1)) (z.model m l).1 good j fun b k => ?_)).of_dvd (by rw [← pow_add, ← pow_add]; exact pow_dvd_pow _ k)
    exact Ideal.mem_of_dvd _ (by rw [← pow_add]; exact pow_dvd_pow _ (by omega)) <| Coords.stab (ν := (z.model m l).2.toAddMonoidHom) (all b (mem_range_succ_iff.2 k) z m j)
      snd_injective (fun _ => (z.model m l).2.map_smul _) (X.pow_mem ((e.axes z.u).mem j) b) (e.smul_mem_cone b z.u) (Prod.ext (zero_add _) (add_zero _))

theorem eventually_middle : ∀ᶠ a in atTop, ∀ l, ∃ c, ∀ (z : Sizes S) (m : (z.nth 0).Middle X a) j,
    Coords e₂ (.id _) (.id _) (middle (a • e.unit z.u) (z.model m l).1) (unfold m.basis (z.model m l).2) 0 (((z.nth 0).axes₂ X).val j ^ c) := by
  filter_upwards [eventually_large X, eventually_model_rows X] with a large rows l
  obtain ⟨c, rows⟩ := (rows l a).exists
  refine ⟨a + c, fun z m j => ?_⟩
  obtain ⟨p, q, x⟩ := axes₂_val (X := X) (z.nth 0) j
  refine ((large.model z m l).2.2.coords (e.smul_mem_cone ..) (rows z m q) (X.pow_mem ((e.axes z.u).mem q) a) (X.pow_mem ((e.axes z.u).mem p) a)).of_dvd ?_
  rw [x, ← pow_add, mul_pow, map_pow, map_pow]
  exact mul_dvd_mul_left _ (pow_dvd_pow _ le_self_add)

theorem eventually_stab_jet : ∀ᶠ a in atTop, ∀ᶠ l in atTop, ∃ c, ∀ (z : Sizes S) (m : (z.nth 0).Middle X a) j,
    Stab e₂ (((z.nth 0).axes₂ X).val j ^ c) (((z.nth (l + 1)).jet X a).obj (z.model m l).1) := by
  obtain ⟨n, d, kills⟩ := exists_kills (X.prod X)
  filter_upwards [eventually_large X, eventually_middle X, eventually_weak X] with a large mid weak
  have fin (z : Size S) (E : (X.prod X).Mod) (_ : Module.Finite (X.prod X).A E) : Module.Finite (X.prod X).A ((z.jet X a).obj E) :=
    finite_outer (((thicken (X.fst X) (e.thick z.t)).obj E).twist _)
  have key (l) : ∃ c, ∀ (z : Sizes S) (m : (z.nth 0).Middle X a), Syzygy e₂ ((z.nth 0).axes₂ X) c l (((z.nth (l + 1)).jet X a).obj (z.model m l).1) := by
    induction l with
    | zero => exact ⟨0, fun _ _ => trivial⟩
    | succ l ih =>
      obtain ⟨c, ih⟩ := ih
      obtain ⟨c', mid⟩ := mid l
      refine (weak (c + c')).imp fun _ weak z m => Syzygy.map (large.keeps _) (weak (z.nth (l + 1 + 1))) (fin _) (large.model z m _).1 ?_
      have := (large.model z m l).1
      refine ⟨_, _, _, _, large.step z m l, Weak.mono ⟨finite_outer _, (large.step z m l).middle, fun j => ?_⟩ le_add_self, fin _ _ this, (ih z m).mono le_self_add⟩
      have := Coords.stab (ν := (unfold m.basis (z.model m l).2).toAddMonoidHom) (mid z m j) injective_id (unfold m.basis _).map_smul
        (Variety.one_mem _) (zero_mem _) (add_zero 0)
      rw [one_mul] at this
      exact this.of_iso ((Mod.twistZero _).symm ≪≫ Map.pushId _)
  filter_upwards [eventually_ge_atTop n] with l le
  obtain ⟨c, key⟩ := key l
  exact ⟨c * n + d, fun z m j => by rw [pow_add, pow_mul]; exact (key z m).stab le (kills _ (Sum.rec (z.nth 0).pos (z.nth 0).pos) j) j⟩

theorem eventually_model : ∀ᶠ a in atTop, ∀ᶠ l in atTop, ∃ c, ∀ (z : Sizes S) (m : (z.nth 0).Middle X a) j,
    Coords e₂ (.id _) (.id _) (z.model m l).1 (z.model m l).2 0 (((z.nth 0).axes₂ X).val j ^ c) := by
  filter_upwards [eventually_large X, eventually_middle X, eventually_stab_jet X] with a large mid stab
  rw [← map_add_atTop_eq_nat 1]
  refine stab.mono fun l ⟨c', stab⟩ => have ⟨c, mid⟩ := mid l; ⟨c + c', fun z m j => ?_⟩
  rw [pow_add]
  exact large.coords (mid z m j) injective_id (fun _ => id) (zero_mem _) ((stab z m j).of_iso ((Map.pushId _).symm ≪≫ Mod.twistZero _))

end GaussianVarieties.Jets
