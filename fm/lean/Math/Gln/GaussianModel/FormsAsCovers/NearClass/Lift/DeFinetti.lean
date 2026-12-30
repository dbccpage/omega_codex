import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.OneCoordinate

noncomputable section
namespace FormsAsCovers.Near.Lift
open GaussianFoundations.Laurent QuaternionForms Set RamanujanBound CategoryTheory Sheaf Grand
open Grand.Lift (Carrier across Seen Fixed Like home commute_spare across_of_lies)
open GaussianFoundations.TestsBoundedBy (odd)
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K R : Type} [OpField K] [Ring R] [BigLength R] (𝕍 : Ambient 𝔽 K) (β : 𝔽.nef) (ν : PolyFun G →ₗ[ℝ] ℝ) {x : K}

def Ambient.own : Subring K where
  carrier := {x | x ∈ Grand.Lift.across (range 𝕍.σ) (range odd) ∧ Lies (𝕍.S ∪ (range odd)ᶜ) x}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨one_mem _, lies_one⟩
  neg_mem' a := ⟨neg_mem a.1, a.2.of (by simp)⟩
  add_mem' a b := ⟨add_mem a.1 b.1, lies_add a.2 b.2⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, lies_mul a.2 b.2⟩

def Ambient.toOwnSubring : A →+* 𝕍.own := 𝕍.σ.codRestrict _ fun a => ⟨forall_mem_range.2 (𝕍.across a), 𝕍.lies a⟩

structure Arrow where
  src : Source 𝔽 𝕍.σ 𝕍.S
  tgt : Source 𝔽 𝕍.σ 𝕍.S
  x : K
  lies : Lies 𝕍.S x
  comm (a) : Commute x (𝕍.σ a)
  maps (g) : ∀ ξ ∈ src.sec g, x • ξ ∈ tgt.sec g

variable {𝕍 β ν}

namespace Arrow
variable (a : Arrow 𝕍)

abbrev id (N : Source 𝔽 𝕍.σ 𝕍.S) : Arrow 𝕍 := ⟨N, N, 1, lies_one, by simp, by simp⟩

def own : 𝕍.own := ⟨a.x, forall_mem_range.2 fun b => across_of_lies (a.lies.mono 𝕍.subset) (a.comm b), a.lies.mono subset_union_left⟩

abbrev on (M : Carrier K R) := (a.src.mono 𝕍.subset).times 𝕍 M (a.tgt.mono 𝕍.subset) a.comm a.maps

def Short (Z : Source 𝔽 𝕍.σ 𝕍.S) : Prop := ∀ g, Z.sec g = a.src.sec g ⊓ (each a.x).ker ∧ a.tgt.sec g = (a.src.sec g).map (each a.x)

variable {m : K →+* K} (o : ∀ a, Lies (range odd \ 𝕍.S) (m a))

abbrev place (F) (π : ℕ → K) (z : ℝ) : Place 𝕍 F :=
  ⟨a.src.mono 𝕍.subset, fun i => m (π i) * a.x, z, fun _ => lies_mul ((o _).mono sdiff_subset) (a.lies.mono 𝕍.subset),
    fun b _ => (commute_spare (o _) (𝕍.lies b)).mul_left (a.comm b)⟩

variable {𝒮 : Set (Sheaf 𝔽 R)} {M : Carrier K R} (h : Has 𝕍 𝒮 M) (H : Sections (Subtype.val : 𝒮 → _) ν β)

def HasRank (ρ : ℝ) : Prop := (moduleLength H.R' (H.im ⟨_, h.sheaf _⟩ ⟨_, h.sheaf _⟩ (a.on M))).toReal = (moduleLength R M.V).toReal * ρ

theorem hasRank_id (N) : (id N).HasRank h H (ν N.chi) :=
  (H.len_im _ _ fun (v : ℕ → M.V) _ (z : diag M.φ 1 v = 0) => by simpa using z).trans (ν.map_smul ..)

theorem hasExpectedLiftRank_place {ρ} (k : a.HasRank h H ρ) {F} {π : ℕ → K} {u} (i : u * u = u) (e : ∀ i, π i * u = π i)
    (inj : ∀ ξ ∈ a.tgt.sec β, ∑ i ∈ F, m (π i) * ξ i = 0 → m u • ξ = 0) : h.HasExpectedLiftRank H (a.place o F π (‖u‖ * ρ)) := by
  have off c : Lies 𝕍.Sᶜ (m c) := (o c).mono fun _ => And.right
  have c x b := commute_spare (o x) (𝕍.lies b)
  replace i : m u * m u = m u := by rw [← map_mul, i]
  let N := a.src.mono 𝕍.subset; let N' := a.tgt.mono 𝕍.subset
  let U := a.tgt.scale off ((o u).mono sdiff_subset) 𝕍.subset i (c u)
  have cu b := (c u b).mul_left (a.comm b)
  let v := N.times 𝕍 M U cu fun g ξ n => ⟨_, a.maps g ξ n, (mul_smul ..).symm⟩
  let w := N.times 𝕍 M N' cu fun g ξ n => mul_smul (m u) _ ξ ▸ a.tgt.smul_mem g (off u) _ (a.maps g ξ n)
  let t : Place 𝕍 F := ⟨U, (m <| π ·), 0, fun _ => (o _).mono sdiff_subset, fun b _ => c _ b⟩
  have e₁ := H.len_comp (h.pt .top) (h.sh t) ⟨_, h.sheaf N⟩ (p := t.row M) (u := v) (q := (a.place o F π (‖u‖ * ρ)).row M)
    (U.rowOn_inj (g := β) (by rintro _ ⟨ξ, n, rfl⟩ z; simpa [smul_smul, i] using inj _ (a.tgt.smul_mem β (off u) ξ n) z))
    fun y : ℕ → M.V => (rowOn_diag M.φ (y := 1) (π' := t.π) (x := m u * a.x) (π := fun i => m (π i) * a.x) (fun i => by simp [t, ← mul_assoc, ← map_mul, e]) y).trans congr($(M.φ.map_one) _)
  have e₂ := H.len_comp ⟨_, h.sheaf N'⟩ (h.sh t) ⟨_, h.sheaf N⟩ (u := v) (q := w) (p := ⟨.id, fun _ _ => rfl, fun g _ n =>
    (Grand.Lift.gc_moduleProduct M.φ).monotone_l (Submodule.map_le_iff_le_comap.2 (a.tgt.smul_mem g (off u))) n⟩) (fun _ _ z => z) fun _ => rfl
  have e₃ := H.len_scale ⟨_, h.sheaf N'⟩ ⟨_, h.sheaf N⟩ (p := a.on M) (q := w) (u := u) ((diag M.φ).comp m)
    (fun x => (N'.times 𝕍 M N' (c x) fun g => a.tgt.smul_mem g (off x)).2)
    (fun x => ⟨N.times 𝕍 M N (c x) fun g => a.src.smul_mem g (off x), fun y : ℕ → M.V => funext fun i =>
      congr($((commute_spare (o x) a.own.2.2).symm.map M.φ) (y i))⟩) fun y : ℕ → M.V => funext fun i => congr($(M.φ.map_mul (m u) a.x) (y i)).symm
  exact (congrArg _ (e₁.trans e₂.symm)).trans (e₃.trans ((congrArg _ k).trans (mul_left_comm ..)))

end Arrow

variable (𝕍 β ν) (ℛ : Set (Arrow 𝕍 × ℝ))

def Ranks : Prop := Realised 𝕍 β ν fun _ _ _ _ _ h H => ∀ p ∈ ℛ, p.1.HasRank h H p.2

structure Lifted (ok : ℕ → Prop) where
  K' : Type
  [field : OpField K']
  j : K →ₒ K'
  T : 𝕍.own →+* K'
  like : Like j 𝕍.own.subtype T
  M : Source 𝔽 𝕍.σ 𝕍.S → Submodule K'ᵐᵒᵖ (ℕ → K')
  fg (N) : (M N).FG
  fixed (N) : Fixed {home} (M N)
  seen {N k} : ok k → Seen (N.sec β) (.range k) → Seen (M N) (.range k)
  rank {N k} : ok k → Seen (N.sec β) (.range k) → (Rk (M N) ⊥).toReal = ν N.chi / ν point
  act_mem {N N' : Source 𝔽 𝕍.σ 𝕍.S} {k} {x : 𝕍.own} : ok k → Seen (N.sec β) (.range k) → Seen (N'.sec β) (.range k) →
    (∀ g, ∀ ξ ∈ N.sec g, x.1 • ξ ∈ N'.sec g) → ∀ ξ ∈ M N, T x • ξ ∈ M N'
  onto {a : Arrow 𝕍} {Z k} : ok k → Seen (a.src.sec β) (.range k) → Seen (a.tgt.sec β) (.range k) → a.Short Z → (M a.src).map (each (T a.own)) = M a.tgt
  rank_map {a : Arrow 𝕍} {ρ k} : ok k → Seen (a.src.sec β) (.range k) → Seen (a.tgt.sec β) (.range k) → (a, ρ) ∈ ℛ →
    (Rk ((M a.src).map (each (T a.own))) ⊥).toReal = ρ / ν point

attribute [instance] Lifted.field
variable {𝕍 β ν ℛ}

theorem seen_le {N : Submodule Kᵐᵒᵖ (ℕ → K)} {k n} (h : Seen N (.range k)) (l : k ≤ n) : Seen N (.range n) :=
  fun ξ m z => h ξ m fun i k => z i (Finset.range_mono l k)

theorem Ranks.lifted_le [Algebra ℚ K] (h : Ranks 𝕍 β ν ℛ) (pos : 0 < ν point) (n : ℕ) [NeZero n] : Nonempty (Lifted 𝕍 β ν ℛ (· ≤ n)) := by
  classical
  obtain ⟨m, o⟩ := Grand.Lift.exists_spare K 𝕍.countable
  obtain ⟨u, Q, idem, size, full, -⟩ := Mx.exists_full K (Fin n) (0 : K)
  have cσ x (a : 𝕍.own) := commute_spare (o x) a.2.2
  let place (a : Arrow 𝕍) (c : K) (ρ) := a.place o (.range n) (fun i => c * Q.inj (.ofNat n i)) (‖u‖ * ρ)
  obtain ⟨𝒯, ⟨X⟩, mem⟩ : ∃ 𝒯 : Set (Place 𝕍 (.range n)), Nonempty (Grand.Lift.Extension (range 𝕍.σ) (range odd) (Slot.z · / ν point) (Rule 𝒯)) ∧
      ∀ {a ρ k c}, (a, ρ) ∈ ℛ ∨ a = .id a.src ∧ ρ = ν a.src.chi → k ≤ n → Seen (a.tgt.sec β) (.range k) → (∀ l : Fin n, l < k → Q.proj l * c = Q.proj l) →
        place a c ρ ∈ 𝒯 := by
    refine ⟨{t | ∀ (R : Type) [Ring R] [BigLength R] (𝒮 : Set (Sheaf 𝔽 R)) M (h : Has 𝕍 𝒮 M) (H : Sections _ ν β), (∀ p ∈ ℛ, p.1.HasRank h H p.2) → h.HasExpectedLiftRank H t},
      Grand.Lift.nonempty_extension fun W ψ => Nonempty.some (Realised.step (β := β) ?_ pos W ψ), fun {a ρ k c} known le seen e R _ _ 𝒮 M h H all => ?_⟩
    · exact fun R _ _ _ _ E => (h R E).imp fun _ => .imp fun H k i => (k i).imp fun h k t m => m _ _ _ h H k
    refine a.hasExpectedLiftRank_place o h H (known.elim (all _) fun e => e.2 ▸ e.1 ▸ Arrow.hasRank_id h H a.src) idem (by simp [mul_assoc]) fun ξ n' z => ?_
    refine seen _ (a.tgt.smul_mem β ((o u).mono fun _ => And.right) ξ n') fun l lt => ?_
    rw [Finset.mem_range] at lt
    refine .trans ?_ (mul_eq_zero_of_right (m (Q.proj ⟨l, by omega⟩)) z)
    simp [-map_mul, Finset.sum_range, Finset.mul_sum, ← mul_assoc, ← map_mul m, e ⟨l, by omega⟩ lt, Q.proj_mul_inj, apply_ite m]
  let m' := m.codRestrict (across (range 𝕍.σ) (range odd)) fun x => forall_mem_range.2 fun a => across_of_lies ((o x).mono sdiff_subset) (cσ x (𝕍.toOwnSubring a))
  let σ' : 𝕍.own →+* across (range 𝕍.σ) (range odd) := Subring.inclusion fun _ => And.left
  let φ := (X.T home).comp m'
  let main N {k} (l : k ≤ n) s : 𝒯 := ⟨place (.id N) 1 (ν N.chi), mem (.inr ⟨rfl, rfl⟩) l s (by simp)⟩
  obtain ⟨Z, hZ, site⟩ : ∃ Z : _ → X.K', (∀ {N k} l s, Z N = X.e home (.sub (@main N k l s))) ∧ ∀ N, Lies {home} (QuaternionForms.img (Z N)) :=
    ⟨fun N => X.e home (if s : Seen (N.sec β) (.range n) then .sub (main N le_rfl s) else .zero), fun l s => congrArg _ (dite_eq_left (seen_le s l)), fun _ => X.lies_e ..⟩
  let W := (Q.map φ).swap
  have ww : W * W = 1 := (full.map φ).swap_swap
  have w i k : W i k = φ (Q.inj k * Q.proj i) := (map_mul φ ..).symm
  let f := LinearMap.funLeft X.K'ᵐᵒᵖ X.K' (Fin.ofNat n)
  let M z := (Mx.spread W (QuaternionForms.img z)).map f
  have rank z : (Rk (M z) ⊥).toReal = n * ‖z‖ := by
    have onto : Function.Surjective (Fin.ofNat n) := fun i => ⟨i, by simp⟩
    rw [← Submodule.map_bot f, Rk.map_eq (LinearMap.funLeft_injective_of_surjective _ _ _ onto), Mx.gauge_spread_bot ww, ENNReal.toReal_mul, Rk_img]; simp
  have map (a : 𝕍.own) z : (M z).map (each (X.T home (σ' a))) = M (X.T home (σ' a) * z) := by
    have e (y : Fin n → X.K') : f (Mx.lin W (X.T home (σ' a) • y)) = X.T home (σ' a) • f (Mx.lin W y) := funext fun i => by
      change ∑ l, W _ l * (_ * y l) = _ * ∑ l, W _ l * y l
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => (w .. ▸ (show Commute (m' _) (σ' a) from Subtype.ext (cσ ..)).map (X.T home) : Commute (W _ l) _).left_comm _
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨y, b, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨X.T home (σ' a) • y, fun i _ => QuaternionForms.mem_img.2 (mul_dvd_mul_left _ (QuaternionForms.mem_img.1 (b i trivial))), rfl⟩, e y⟩
    · rintro _ ⟨_, ⟨y, b, rfl⟩, rfl⟩
      choose c k using fun i => QuaternionForms.mem_img.1 (b i trivial)
      obtain rfl : y = X.T home (σ' a) • fun i => z * c i := funext fun i => (k i).trans (mul_assoc ..)
      exact ⟨_, ⟨_, ⟨_, fun i _ => mul_mem_img z (c i), rfl⟩, rfl⟩, (e _).symm⟩
  have image {a d : 𝒯} {y} (k : Onto a.1 d.1 (Subtype.val y)) : QuaternionForms.img (X.T home y * X.e home (.sub a)) = QuaternionForms.img (X.e home (.sub d)) := by
    have := X.rule home (x := y) (.onto a d k)
    rwa [norm_eq_zero.1 ((X.norm_e home .zero).trans (zero_div _)), img_zero, sup_bot_eq] at this
  have zero (N : Source 𝔽 𝕍.σ 𝕍.S) g : ⊥ = N.sec g ⊓ (each 1).ker ∧ N.sec g = (N.sec g).map (each 1) := by constructor <;> ext <;> aesop
  refine ⟨X.K', X.j, (X.T home).comp σ', ⟨fun a => X.const _ (σ' a), fun {g} a b k e => ?_, fun a _ => X.lies _ (σ' a), fun u v => ?_⟩,
    (M <| Z ·), fun P => .map _ (by simp [Mx.spread_img]), ?_, ?_, fun l s => ?_, fun {N N' _ x} l s s' k ξ n => ?_, fun {a Y _} l s s' k => ?_, fun {a ρ _} l s s' k => ?_⟩
  · exact (X.smul home (σ' a) (σ' b) e.symm (forall_mem_range.2 k) fun _ _ => rfl).trans (congrArg (X.T · _) (k _))
  · refine .trans ?_ (X.rk (odd <| u ·) (σ' <| v ·))
    congr 2; ext i k
    exact (X.smul (g := 1) home (σ' _) (σ' _) (one_smul ..).symm (fun _ _ => rfl) fun t n =>
      Equiv.swap_apply_of_ne_of_ne (fun e => n ⟨_, e.symm⟩) fun e => n ⟨_, e.symm⟩).trans (congrArg (X.T · _) (Equiv.swap_apply_left ..))
  · rintro P g k _ ⟨x, a, rfl⟩
    refine ⟨g • x, (Mx.mem_spread ww).2 fun i => ?_, rfl⟩
    have fix (y) : g • φ y = φ y := (X.lies home (m' y) (S := ∅) ((o y).mono fun _ h => .inl h.1)).fixed (by simpa using k)
    simpa [(site P).fixed k, Matrix.mulVec, dotProduct, Finset.smul_sum, w, fix] using (RIdeal.smul_mem_copy (g := g)).2 ((Mx.mem_spread ww).1 a i)
  · rintro N k le s _ ⟨_, ⟨z, a, rfl⟩, rfl⟩ none
    let x := ∑ i : Fin n with i.1 < k, Q.inj i * Q.proj i
    have := @image (main N le s) ⟨place (.id N) x (ν N.chi), mem (.inr ⟨rfl, rfl⟩) le s fun l lt => by simp [x, Finset.mul_sum, ← mul_assoc, Q.proj_mul_inj, lt]⟩ (m' x)
      ⟨(o x).mono sdiff_subset, fun a => cσ x (𝕍.toOwnSubring a), 1, .zero .., by simp, fun _ => by simp [main, place]; rfl, zero N⟩
    suffices z = 0 by simp [this]
    refine funext fun l => Grand.Lift.eq_zero_of_norm ((Grand.Lift.norm_eq_of_img this).trans ((X.norm_e ..).trans (X.norm_e home (.sub (main N le s))).symm))
      (hZ le s ▸ a l trivial) ?_
    change φ x * _ = 0
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i lt => .trans ?_ (mul_eq_zero_of_right (φ (Q.inj i * Q.proj l)) (none i (by simpa using lt)))
    change _ = _ * ∑ l, W (Fin.ofNat n i) l * z l
    simp only [Finset.mul_sum, w, ← mul_assoc, ← map_mul φ]
    rw [Fintype.sum_eq_single l fun k e => by simp [-map_mul, mul_assoc (Q.inj i) (Q.proj l), Q.proj_mul_inj, e.symm]]
    simp [-map_mul, mul_assoc (Q.inj i) (Q.proj l)]
  · rw [rank, hZ l s, X.norm_e]; simp [main, place, size, mul_div_assoc, NeZero.ne n]
  · have := X.rule home (x := σ' x) (.act (main N l s) (main N' l s') x.2.1 (fun _ => by simpa [main, place] using! (cσ _ x).eq) k)
    rw [← hZ l s, ← hZ l s', sup_eq_right] at this
    exact Submodule.map_mono (Submodule.map_mono (Submodule.pi_mono fun _ _ => this)) ((map x _).le ⟨ξ, n, rfl⟩)
  · have := @image (main a.src l s) (main a.tgt l s') (σ' a.own)
      ⟨a.lies.mono 𝕍.subset, a.comm, a.x, Y.mono 𝕍.subset, a.comm, fun _ => by simpa [main, place] using! (cσ _ a.own).eq, k⟩
    rw [← hZ l s, ← hZ l s'] at this
    exact (map a.own _).trans congr((Mx.spread W $this).map f)
  have := @image (main a.src l s) ⟨place a 1 ρ, mem (.inl k) l s' (by simp)⟩ (σ' a.own)
    ⟨a.lies.mono 𝕍.subset, a.comm, 1, .zero .., by simp, fun _ => by simpa [main, place] using! (cσ _ a.own).eq, zero a.src⟩
  rw [RingHom.comp_apply, map, rank, hZ l s, Grand.Lift.norm_eq_of_img this, X.norm_e]; simp [place, size, mul_div_assoc, NeZero.ne n]

end FormsAsCovers.Near.Lift
