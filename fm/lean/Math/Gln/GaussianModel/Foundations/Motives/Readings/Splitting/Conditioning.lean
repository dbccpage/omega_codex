import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.DigitPlacements
import Gln.GaussianModel.Foundations.ChargedBits.Main

noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology Equiv TestsBoundedBy
variable {L K : Lin} {R : Type} [Ring R]

def toEnd : End L →+* AddMonoid.End L.M :=
  ⟨⟨⟨fun f => AddMonoidHom.mk' (fun u => f (fun _ => u) ()) fun _ _ => congrFun (map_add f _ _) (), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem isGraph_toEnd (f : End L) : IsGraph f.graph (toEnd f) := fun _ => Lin.Map.mem_graph.trans ⟨(congrFun · ()), fun h => funext fun _ => h⟩

theorem exists_ofEnd (op : R →+* AddMonoid.End L.M) {G : R → Graph L} (h : ∀ a, IsGraph (G a) (op a)) : ∃ f : R →+* End L, ∀ a, (f a).graph = G a :=
  ⟨.mk' ⟨⟨fun a => ⟨fun x i => op a (x i), G a, fun _ _ => (h a _).trans ⟨fun h => funext fun _ => h, (congrFun · ())⟩⟩,
    Lin.Map.ext fun x => funext fun i => congr($(op.map_one) (x i))⟩, fun a b => Lin.Map.ext fun x => funext fun i => congr($(op.map_mul a b) (x i))⟩
    fun a b => Lin.Map.ext fun x => funext fun i => congr($(op.map_add a b) (x i)), fun a => (isGraph_toEnd _).unique (h a)⟩

theorem mor_toEnd [Ranked L] [Degrees L] {f : End L} {D} (h : Size f D) : Mor (toEnd f) D := ⟨_, isGraph_toEnd f, size_iff.1 h⟩

theorem hasSwaps [World L] {Γ : Rules} (ρ : Action Γ L) (c : ∀ s t, Γ.Const {s, t} (Γ.swap s t)) (sq : ∀ s t, Γ.swap s t * Γ.swap s t = 1) :
    (Neutral : Class L).HasSwaps := fun g R _ fix ι _ X ε p => by
  obtain ⟨Y, ⟨I, o⟩, d⟩ := ρ.dense.exists_dist_lt X (half_pos p)
  obtain ⟨h, ⟨u, m, e⟩, k⟩ := exists_swaps g (fun h => ∃ u : Auto L, u.1.1 ∈ ends (On Rᶜ) ∧ u.emb X = perm h X) ⟨1, one_mem _, by simp⟩
    (fun s t h a b ⟨u, m, e⟩ => ⟨ρ.auto (c s t) (c s t) (sq s t) (sq s t) * u,
      mul_mem ⟨_, ρ.isGraph _, On.mono (ρ.on_graph (c s t).1) (by grind)⟩ m, by
        rw [Auto.emb_mul, e, perm_mul]; exact Auto.emb_eq _ ((ρ.isGraph _).sends.1 (ρ.swaps s t _)) (by simp)⟩) I
  obtain ⟨G, x, n⟩ := u.1.2
  refine ⟨u.equiv, G, u.emb X, n, x.of_ends m, fun _ => (x _).trans eq_comm, fun _ => u.mem_emb.symm, ?_⟩
  grw [e, dist_triangle_right _ _ (perm h Y), Emb.dist_eq, On.congr o fun s m => k s (.inl m), Emb.dist_eq]; linarith

theorem exists_action [Ranked K] [Degrees K] (W : Germ K) (units : (W.rules 0 0).HasUnits) (t : ℕ → W.ring) {b : ℕ → ℝ} (p : ∀ k, 0 < b k)
    (h : ∀ k, ∃ f, toEnd f = (t k).1 ∧ rk f.range ≤ b k) : ∃ (L : Lin) (_ : World L) (d : DivHom K L) (ρ : W.ring →+* End L) (C : ℝ),
      (Neutral : Class L).HasSwaps ∧ (∀ I a, a.1 ∈ W.gen I → On I (ρ a).graph) ∧ (∀ a D, Mor a.1 D → Size (ρ a) (d.div D)) ∧
        (∀ s t a b, (W.rules 0 0).swap s t * a = b * (W.rules 0 0).swap s t → perm (swap s t) (ρ a).graph = (ρ b).graph) ∧
          ∀ k, rk (ρ (t k)).range ≤ C * ((k + 1) ^ 2 * b k) := by
  have q (k : ℕ) : 0 < (k + 1) ^ 2 * b k := mul_pos (by positivity) (p k)
  obtain ⟨A, err, mor, ker⟩ := W.exists_approx t fun k => ⟨((k + 1) ^ 2 * b k)⁻¹, inv_nonneg.2 (q k).le⟩
  have le (k : ℕ) : A.fine k ≤ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    obtain ⟨f, e, l⟩ := h k
    refine (inv_mul_le_iff₀ (q k)).2 ?_
    have := ker (t k) f.ker fun x m => e ▸ congrFun (Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 m)) ()
    have r := f.rk_ker_add_range
    rw [Nat.cast_succ, mul_comm, inv_mul_cancel_left₀ (by positivity)]; simp at r; exact (sub_le_sub_left this _).trans (by linarith)
  obtain ⟨L, w, ρ, C, sum, -⟩ := exists_tensorDegreeStructure_hasSum_le A
    ⟨mor, ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).of_nonneg_of_le A.fine_nonneg le⟩ err units
  have sq s t : (W.rules 0 0).swap s t * (W.rules 0 0).swap s t = 1 := Subtype.ext (congrArg (·.1.1)
    (map_mul_eq_one W.θ (a := ⟨swap s t, _, swap_fix s t⟩) (b := ⟨swap s t, _, swap_fix s t⟩) (Subtype.ext (swap_mul_self s t))))
  obtain ⟨f, e⟩ := exists_ofEnd ρ.op ρ.isGraph
  refine ⟨L, w, ⟨ρ.div, ρ.div_inf, ρ.divisorDegree_div⟩, f, C, hasSwaps ρ (fun s t => ⟨W.θ_mem (swap_fix s t), mor_zero.2 (W.θ _).1.2⟩) sq,
    fun I a m => e a ▸ ρ.on_graph (Subring.subset_closure m), fun a D m => size_iff.2 (e a ▸ ⟨ρ.bdl_graph a, (ρ.deg_graph m).ge⟩), fun s t a b h => ?_, fun k => ?_⟩
  · have c : (W.rules 0 0).Const {s, t} ((W.rules 0 0).swap s t) := ⟨W.θ_mem (swap_fix s t), mor_zero.2 (W.θ _).1.2⟩
    let u := ρ.auto c c (sq s t) (sq s t)
    rw [← u.emb_eq ((ρ.isGraph _).sends.1 (ρ.swaps s t _)) (by simp)]
    refine u.emb_eq (fun x m => ?_) (by simp)
    rw [e, ρ.isGraph] at m ⊢; rw [← m]
    exact congr($(show ρ.op _ * ρ.op a = ρ.op b * ρ.op _ from SemiconjBy.map h ρ.op) _).symm
  refine le_trans (le_of_eq ?_) ((inv_mul_le_iff₀' (q k)).1 (le_hasSum sum k fun _ _ => mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (rk_le_one _))))
  rw [← e, show Lin.Sub.comap _ _ = (f (t k)).ker by ext; simp [Lin.Map.mem_graph]; rfl, eq_sub_iff_add_eq', Lin.Map.rk_ker_add_range]; simp

theorem le_of_pow_le {x r C : ℝ} (p : 0 ≤ r) (h : ∀ᶠ n : ℕ in atTop, x ^ n ≤ C * (n ^ 4 * r ^ n)) : x ≤ r := not_lt.1 fun l => by
  have q := p.trans_lt l
  obtain ⟨n, a, b⟩ := (h.and (((tendsto_pow_const_mul_const_pow_of_lt_one 4 (div_nonneg p q.le) ((div_lt_one q).2 l)).const_mul C).eventually_lt_const
    (u := 1) (by simp))).exists
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity)] at b; linarith

variable [World L] (gen : Set ℕ → Set (End L)) (tests : Set (ℕ → Placement → End L))

structure Lies (I : Finset Site) (a : Placement → End L) : Prop where
  mem : ∀ᶠ p in apart, a p ∈ gen (p '' I)
  fixed {σ : Perm Site} : (∀ s ∈ I, σ s = s) → ∀ᶠ p in apart, a (p ∘ σ) = a p

theorem tendsto_place (σ : Perm Site) : Tendsto (· ∘ σ) apart apart := tendsto_iff_eventually.2 fun _ h =>
  let ⟨F, h⟩ := eventually_apart.1 h
  eventually_apart.2 ⟨F.image σ, fun _ i => h _ (i.comp σ.injective.injOn fun _ => Finset.mem_image_of_mem _)⟩

variable {gen} in
theorem Lies.comp {I a} (l : Lies gen I a) (σ : Perm Site) : Lies gen (I.image σ) fun p => a (p ∘ σ) :=
  ⟨by simpa [Set.image_image] using (tendsto_place σ).eventually l.mem, fun {τ} k => by
    simpa [Function.comp_def] using (tendsto_place σ).eventually (l.fixed (σ := σ⁻¹ * τ * σ) fun s m => by simp [k _ (Finset.mem_image_of_mem σ m)])⟩

structure Transfer (K : Lin) [World K] extends Link L K, DivHom L K where
  exists_to {I a D} : Lies gen I a → (∀ p, Size (a p) D) → ∃ f, To a f ∧ On I f.graph ∧ Size f (div D)
  test {a} {x r : ℝ} : a ∈ tests → 0 ≤ r → (∀ n, ∀ᶠ p in apart, rk (a n p).range ≤ r ^ n) → (∀ n, ∃ f, To (a n) f ∧ x ^ n ≤ rk f.range) → x ≤ r
  swap {a f g} (s t : Site) : To a f → To (fun p => a (p ∘ swap s t)) g → perm (swap s t) f.graph = g.graph

variable {gen tests}

theorem Transfer.perm_eq [World K] (T : Transfer gen tests K) {I a b D f f'} {g : Perm Site} (l : Lies gen I a) (z : ∀ p, Size (a p) D) (t : T.To a f)
    (u : T.To b f') (e : ∀ᶠ p in apart, a (p ∘ g) = b p) : perm g f.graph = f'.graph := by
  choose F v o _ using fun σ => T.exists_to (l.comp σ) fun p => z _
  obtain rfl := T.eq (v 1) t (by simp)
  obtain ⟨h, x, k⟩ := exists_swaps g (fun h => perm h (F 1).graph = (F h).graph) (perm_one _) (fun s t h _ _ e => by
    rw [perm_mul, e]; exact T.swap s t (v h) (v (Equiv.swap s t * h))) I
  rw [← On.congr (o 1) (g := h) fun s m => k s (.inl (by simpa using m)), x, ← T.eq (v g) u e, T.eq (v h) (v g)]
  simpa [Function.comp_def] using (tendsto_place g).eventually (l.fixed (σ := g⁻¹ * h) fun s m => by simp [k s (.inl m)])

variable (mono : Monotone gen) (comm : ∀ {S T a b}, Disjoint S T → a ∈ gen S → b ∈ gen T → Commute a b)
include mono comm

theorem Hidden.exists_germ [Ranked K] [Degrees K] (H : Hidden L K) :
    ∃ W : Germ K, (∀ s t, ((W.rules 0 0).swap s t).1 = toEnd (H.θ (swap s t))) ∧
      ∀ {I a D f}, Lies gen I a → (∀ p, Size (a p) D) → H.To a f → toEnd f ∈ W.gen I := by
  let P I f := ∃ a D, Lies gen I a ∧ (∀ p, Size (a p) D) ∧ H.To a f
  let θ : finitary →* ends (Neutral : Class K) := ⟨⟨fun σ => ⟨toEnd (H.θ σ), mor_zero.1 (mor_toEnd (H.size_θ _))⟩, Subtype.ext (by simp [H.θ_one])⟩,
    fun σ τ => Subtype.ext (by simp [H.θ_mul _ σ.2.choose_spec])⟩
  have far {I J f} {σ : Perm Site} (d : Disjoint I J) (k : ∀ s ∉ J, σ s = s) : P I f → Commute (H.θ σ) f := fun ⟨a, D, l, s, t⟩ => by
    obtain ⟨g, u, -⟩ := H.exists_to fun p => s (p ∘ σ)
    exact H.conj t (H.eq u t (l.fixed fun s m => k s (Finset.disjoint_left.1 d m)) ▸ u)
  refine ⟨⟨fun I => toEnd '' {f | P I f ∨ ∃ σ : Perm Site, (∀ s ∉ I, σ s = s) ∧ H.θ σ = f}, fun I J le => Set.image_mono fun f => Or.imp ?_ ?_, ?_, ?_,
    θ.toHomUnits, fun h => Subring.subset_closure ⟨_, .inr ⟨_, h, rfl⟩, rfl⟩, ?_⟩, fun _ _ => rfl, fun l s t => ⟨_, .inl ⟨_, _, l, s, t⟩, rfl⟩⟩
  · exact fun ⟨a, D, l, r⟩ => ⟨a, D, ⟨l.mem.mono fun p m => mono (Set.image_mono le) m, fun h => l.fixed fun s m => h s (le m)⟩, r⟩
  · exact .imp fun σ => .imp_left fun h s m => h s (mt (@le s) m)
  · rintro I J _ _ d ⟨f, h, rfl⟩ ⟨g, k, rfl⟩
    refine Commute.map ?_ toEnd
    obtain h | ⟨σ, h, rfl⟩ := h <;> obtain k | ⟨τ, k, rfl⟩ := k
    · obtain ⟨⟨a, -, l, -, t⟩, b, -, m, -, u⟩ := And.intro h k
      refine H.eq (H.mul t u) (H.mul u t) ?_
      filter_upwards [l.mem, m.mem, eventually_injOn (I ∪ J)] with p x y i
      exact comm ((Finset.disjoint_coe.2 d).image i (by simp) (by simp)) x y
    · exact (far d k h).symm
    · exact far d.symm h k
    · have := Finset.disjoint_left.1 d
      rw [commute_iff_eq, ← H.θ_mul _ h, (Perm.Disjoint.commute fun s => by grind).eq, H.θ_mul _ k]
  · rintro I _ ⟨f, ⟨a, D, -, s, t⟩ | ⟨σ, -, rfl⟩, rfl⟩
    · obtain ⟨g, u, s⟩ := H.exists_to s; exact ⟨_, mor_toEnd (H.eq u t (by simp) ▸ s)⟩
    · exact ⟨_, mor_toEnd (H.size_θ σ)⟩
  · rintro I _ ⟨σ, F, fin⟩ ⟨f, ⟨a, D, l, s, t⟩ | ⟨τ, h, rfl⟩, rfl⟩
    · obtain ⟨g, u, -⟩ := H.exists_to fun p => s (p ∘ σ)
      exact ⟨_, ⟨g, .inl ⟨_, D, l.comp σ, fun p => s _, u⟩, rfl⟩, congrArg toEnd (H.conj t u)⟩
    · have k s (m : s ∉ I.image σ) : (σ * τ * σ⁻¹) s = s := by simp [h (σ.symm s) fun h => m (Finset.mem_image.2 ⟨_, h, by simp⟩)]
      exact ⟨_, ⟨_, .inr ⟨_, k, rfl⟩, rfl⟩, congrArg toEnd (show H.θ σ * H.θ τ = H.θ _ * H.θ σ by rw [← H.θ_mul _ fin, ← H.θ_mul _ k]; simp)⟩

theorem exists_transfer (count : tests.Countable) (copy : End L →+* Placement → End L) {I} (lies : ∀ a, Lies gen I (copy a))
    (size : ∀ a p, Size a 0 → Size (copy a p) 0) : ∃ (K : Lin) (_ : World K), (Neutral : Class K).HasSwaps ∧ Nonempty (Transfer gen tests K) := by
  obtain ⟨K, _, _, ⟨H⟩⟩ := exists_hidden L
  obtain ⟨W, θ, mem⟩ := H.exists_germ mono @comm
  have units : (W.rules 0 0).HasUnits := fun ι _ _ _ => by
    choose f t s using fun a : Neutral.subring (L := L) Unit => H.exists_to (size a.1 · (size_zero.2 a.2))
    have sub a b : f (a - b) = f a - f b := H.eq (t _) (H.sub (t a) (t b)) (by simp)
    let g : _ →+* W.ring := (toEnd.comp (.mk' ⟨⟨f, H.eq (t 1) H.one (by simp)⟩, fun a b => H.eq (t _) (H.mul (t a) (t b)) (by simp)⟩
      (AddMonoidHom.ofMapSub f sub).map_add)).codRestrict _ fun a => W.gen_mem (mem (lies _) (size a.1 · (size_zero.2 a.2)) (t a))
    obtain ⟨U, n, one, mul, -⟩ := exists_units L ι
    refine ⟨fun i j => g ⟨U i j, size_zero.1 (n i j)⟩, fun i j => mor_toEnd (map_zero H.div ▸ s _), ?_, fun i j k l => ?_⟩
    · rw [← map_sum, ← g.map_one]; exact congrArg g (Subtype.ext (by simpa))
    · rw [← map_mul, ← g.map_zero, ← apply_ite]; exact congrArg g (Subtype.ext ((mul ..).trans (by split <;> rfl)))
  obtain ⟨u, all⟩ := Set.countable_iff_exists_subset_range.1 (count.prod (Set.countable_univ (α := {r : ℚ // 0 < r})))
  let b (k : ℕ) : ℝ := (u k.unpair.1).2.1 ^ k.unpair.2
  have pos k : 0 < b k := pow_pos (Rat.cast_pos.2 (u _).2.2) _
  have ex (k : ℕ) : ∃ t : W.ring, (∃ f, toEnd f = t.1 ∧ rk f.range ≤ b k) ∧
      ∀ f (r : W.ring), H.To ((u k.unpair.1).1 k.unpair.2) f → toEnd f = r.1 → rk f.range ≤ b k → r = t := by
    by_cases h : ∃ f, ∃ r : W.ring, H.To ((u k.unpair.1).1 k.unpair.2) f ∧ toEnd f = r.1 ∧ rk f.range ≤ b k
    · obtain ⟨f, r, t, e⟩ := h; exact ⟨r, ⟨f, e⟩, fun g s v x _ => Subtype.ext (by rw [← x, ← e.1, H.eq v t (by simp)])⟩
    · exact ⟨0, ⟨0, rfl, by simpa using (pos k).le⟩, fun f r x y z => (h ⟨f, r, x, y, z⟩).elim⟩
  choose t le unique using ex
  obtain ⟨M, w, d, ρ, C, swaps, o, mor, conj, rank⟩ := exists_action W units t pos le
  refine ⟨M, w, swaps, ⟨{
    To a g := ∃ f, ∃ m : toEnd f ∈ W.ring, H.To a f ∧ ρ ⟨_, m⟩ = g
    one := ⟨1, one_mem _, H.one, ρ.map_one⟩
    mul := fun ⟨f, m, t, e⟩ ⟨g, n, u, k⟩ => ⟨f * g, mul_mem m n, H.mul t u, e ▸ k ▸ ρ.map_mul ⟨_, m⟩ ⟨_, n⟩⟩
    sub := fun ⟨f, m, t, e⟩ ⟨g, n, u, k⟩ => ⟨f - g, sub_mem m n, H.sub t u, e ▸ k ▸ ρ.map_sub ⟨_, m⟩ ⟨_, n⟩⟩
    eq := by rintro a b _ _ ⟨f, m, t, rfl⟩ ⟨g, n, u, rfl⟩ e; cases H.eq t u e; rfl
    div := d.div ∘ₗ H.div
    div_inf := by simp [H.div_inf, d.div_inf]
    divisorDegree_div := by simp [H.divisorDegree_div, d.divisorDegree_div]
    exists_to l s := let ⟨f, t, z⟩ := H.exists_to s; ⟨_, ⟨f, W.gen_mem (mem l s t), t, rfl⟩, o _ _ (mem l s t), mor _ _ (mor_toEnd z)⟩
    swap s t := by rintro ⟨f, m, x, rfl⟩ ⟨g, n, y, rfl⟩; exact conj s t _ _ (Subtype.ext (by
      rw [Subring.coe_mul, Subring.coe_mul, θ]; exact congrArg toEnd (H.conj x y)))
    test {a x r} m p h k := le_of_forall_lt_rat_imp_le fun q l => ?_ }⟩⟩
  obtain ⟨j, e⟩ := @all (a, ⟨q, Rat.cast_pos.1 (p.trans_lt l)⟩) ⟨m, trivial⟩
  have := p.trans_lt l
  refine le_of_pow_le (C := |C| * 16) this.le ((eventually_gt_atTop j).mono fun n g => ?_)
  obtain ⟨_, ⟨f, m, v, rfl⟩, x⟩ := k n
  have B : b (j.pair n) = q ^ n := by simp [b, e]
  rw [unique (j.pair n) f ⟨_, m⟩ (by simpa [e]) rfl ((H.rank v (h n)).trans (by rw [B]; gcongr))] at x
  have lt : (j.pair n + 1 : ℝ) ≤ (2 * n) ^ 2 := mod_cast (Nat.pair_lt_max_add_one_sq j n).trans_le (by gcongr; omega)
  grw [x, rank, B, le_abs_self C, lt]; exact le_of_eq (by ring)

end GaussianFoundations.Motives.Split
