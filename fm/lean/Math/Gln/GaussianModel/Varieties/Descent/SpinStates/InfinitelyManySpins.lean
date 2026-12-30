import Gln.GaussianModel.Varieties.Descent.SpinStates.RationalApproximation
import Gln.GaussianModel.Varieties.Descent.SpinStates.SubquotientCopies
noncomputable section
namespace GaussianVarieties.Descent.Setting
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology Function
open GaussianFoundations (Site)
open scoped Finset
variable {F U V : Type} [OpField F] [OpField U] [OpField V] {φ : F →ₒ U} (X : Setting φ) {O T Z : Set Site} {s t : Finset ℕ} {f : U}

theorem _root_.GaussianVarieties.Descent.exists_range_eq (c : T.Countable) (i : T.Infinite) : ∃ a : Frame, Set.range a = T :=
  have := c.to_subtype; have := i.to_subtype; let ⟨e⟩ : Nonempty (ℕ ≃ T) := inferInstance
  ⟨⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective⟩, (e.surjective.range_comp _).trans Subtype.range_coe⟩

theorem norm_P : ‖X.P s‖ = ‖X.p 2‖ ^ #s := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih => simp [X.P_insert n, (((X.summand 2).1.image _).apart (φ.lies_iff.1 X.P_local.1) (X.disjoint_sites n X.subset)).rank_mul, ih, n, pow_succ']

theorem P_absorb (l : t ⊆ s) : φ (X.P s) * φ (X.P t) = φ (X.P s) := by rw [← X.P_mul l, map_mul, ← (X.commute_P X.P_local).right_comm, P_idem]

theorem P_mul_eq (l : t ⊆ s) (m : f ∈ X.locals t) (e : φ (X.P t) * f = f) : φ (X.P s) * f = f * φ (X.P (s \ t)) := by rw [← X.P_mul l, map_mul, ← (X.commute_P m).right_comm, e]

theorem mul_P (l : t ⊆ s) (e : f * φ (X.P t) = f) : f * φ (X.P s) = f * φ (X.P (s \ t)) := by rw [← X.P_mul l, map_mul, ← mul_assoc, e]

variable (O) in
structure MiddleSummandSupportedOn : Prop where
  subset : O ⊆ X.S
  lies : Lies O (X.p 2)
  marks (j) : Lies O (X.p 2 * X.μ j)
  small : ‖X.p 2‖ < 1
  relation : rdim U (img X.E (φ (X.p 2))) = rdim U (img X.E (φ (X.p 0))) + rdim U (img X.E (φ (X.p 1)))

namespace Stage
attribute [instance] finite_A finite_B
variable {X} {ε : ℝ} (G : X.Stage T s ε)

abbrev top := img G.A (X.P s)
abbrev bot := img G.B (X.P s)
def rank (t : Finset ℕ) (f : U) := exc (img (along φ.toRingHom G.A) (f * φ (X.P (s \ t)))) (along φ.toRingHom G.B)
def ring := keeping (along φ.toRingHom G.top) ⊓ keeping (along φ.toRingHom G.bot)

theorem rank_map (f) : G.rank t (φ f) = exc (img G.A (f * X.P (s \ t))) G.B := by
  rw [rank, ← map_mul, ← OpHom.coe_toRingHom, ← along_img, exc, ← along_sup, rdim_along_eq, rdim_along_eq, exc]

variable (sT : ∀ i, X.Γ i '' X.S ⊆ T)
include sT

theorem off (m : f ∈ X.locals t) : f ∈ lying U G.Dᶜ := Lies.mono m.1 ((Set.iUnion₂_subset fun i _ => sT i).trans G.disjoint.subset_compl_right)
theorem local_keeps (m : f ∈ X.locals t) : f ∈ keeping (along φ.toRingHom G.A) ∧ f ∈ keeping (along φ.toRingHom G.B) := G.keeps f (G.off sT m) fun i _ => X.keeps_mark m i

theorem excess_img_img_along_eq (Y) : exc (img Y (φ (X.P t))) (img (along φ.toRingHom G.B) (φ (X.P t))) = exc (img Y (φ (X.P t))) (along φ.toRingHom G.B) :=
  relDim_img_img_of_idempotent X.P_idem (G.local_keeps sT X.P_local).2

theorem dim_eq : exc G.top G.bot = G.rank ∅ 1 := by
  rw [rank, one_mul, ← G.excess_img_img_along_eq sT, exc, ← rdim_along_eq φ.toRingHom, ← rdim_along_eq φ.toRingHom, along_sup, along_img, along_img, Finset.sdiff_empty]; rfl

theorem excess_img_eq_rank (l : t ⊆ s) (e : f * φ (X.P t) = f) : exc (img (along φ.toRingHom G.A) (f * φ (X.P (s \ t)))) (along φ.toRingHom G.bot) = G.rank t f := by
  rw [rank, ← X.mul_P l e, ← img_img, along_img]; exact G.excess_img_img_along_eq sT _

theorem mem_ring (l : t ⊆ s) (m : f ∈ X.locals t) (e : f * φ (X.P t) = f) : f ∈ G.ring :=
  have k {A} (k : φ (X.P s) * f ∈ keeping (along φ.toRingHom A)) : f ∈ keeping (along φ.toRingHom (img A (X.P s))) := by
    rw [mem_keeping, along_img, img_img]
    refine le_of_eq_of_le ?_ (img_mono (mem_keeping.1 k))
    rw [img_img, OpHom.coe_toRingHom, mul_assoc, X.mul_P l e, (X.commute_P m).eq, ← mul_assoc, X.P_absorb Finset.sdiff_subset]
  (G.local_keeps sT (mul_mem X.P_local (X.locals_mono l m))).imp k k

theorem lies (h : X.MiddleSummandSupportedOn O) : Lies (X.sites O s ∪ G.D) G.top ∧ Lies (X.sites O s ∪ G.D) G.bot := by
  have lP {t} (l : t ⊆ s) : X.P t ∈ lying F (X.sites O s) := X.P_mem fun i m => (h.lies.image _).mono (X.subset_sites (l m))
  have c {x y : F} (l : Lies (X.sites O s ∪ G.D)ᶜ x) (k : y ∈ lying F (X.sites O s)) := commute_lies l (Lies.mono k Set.subset_union_left) disjoint_compl_left
  have k x (l : Lies (X.sites O s ∪ G.D)ᶜ x) := G.keeps (φ (X.P s * x))
    (map_mul φ .. ▸ mul_mem (G.off sT X.P_local) (φ.lies_iff.2 (l.mono fun _ m k => m (.inr k)))) fun i m j => by
      refine (projects_span (((X.code.smul (X.Γ i)).map φ).idem j)).keeps (.map ?_ φ)
      have o := commute_lies ((X.code.marks j).image (X.Γ i)) (φ.lies_iff.1 (X.P_local (s := s \ {i})).1) (X.disjoint_sites (by simp) X.subset)
      have e := X.P_one ▸ X.P_mul (Finset.singleton_subset_iff.2 m)
      have a : Commute (X.Γ i • X.μ j) (X.P s) := e ▸ (((X.summand 2).smul (X.Γ i)).3 j).symm.mul_right o
      have b := c l (y := X.P s * X.Γ i • X.μ j) <| by
        rw [← e, ← o.right_comm, ← smul_mul']; exact mul_mem (((h.marks j).image _).mono (X.subset_sites m)) (lP Finset.sdiff_subset)
      rw [commute_iff_eq, ← mul_assoc, a.eq, ← b.eq, ← mul_assoc, (c l (lP subset_rfl)).eq]
  have f {A : Submodule F F} [Module.Finite F A] (k : ∀ x, Lies (X.sites O s ∪ G.D)ᶜ x → φ (X.P s * x) ∈ keeping (along φ.toRingHom A)) : Lies (X.sites O s ∪ G.D) (img A (X.P s)) :=
    lies_of_keeps ((s.countable_toSet.biUnion fun _ _ => (X.code.countable.mono (h.subset.trans Set.subset_union_left)).image _).union G.countable) fun x l => by
      rintro _ ⟨a, m, rfl⟩
      obtain ⟨e, p⟩ := exists_projects A
      refine mem_img.2 ⟨a * (X.P s * x), p.mem_iff.2 (φ.injective (by simpa using (p.along φ.toRingHom).mul (k x l _ (Ideal.mem_map_of_mem _ m)))), ?_⟩
      rw [mul_assoc, (c l (lP subset_rfl)).right_comm, φ.injective ((map_mul ..).trans X.P_idem), ← mul_assoc]; rfl
  exact ⟨f (k · · |>.1), f (k · · |>.2)⟩
end Stage

structure Spins (O Z : Set Site) (𝒱 : Ultrafilter ℕ) (Λ : (ℕ → U) →+* V) (𝒯 : Set (Finset ℕ × F)) where
  home : Frame
  own (i) : X.Γ i '' O ⊆ .range home
  off : Disjoint (.range home) (Z ∪ ⋃ i, X.Γ i '' (X.S \ O))
  c : U →+ V
  ring : Subring U
  hom : HomOn ring c
  smul {g : Sym} : g • home = home → ∀ x, g • c x = c (g • x) ∧ (x ∈ ring → g • x ∈ ring)
  spect {x} (y) : home ⫫ x → c (x * y) = Λ (fun _ => x) * c y
  unit (t : Finset ℕ) : c (φ (X.P t)) = 1
  mem {t : Finset ℕ} {x} : x ∈ X.locals t → x * φ (X.P t) = x → x ∈ ring
  tamed (i) : ∃ (A B : ℕ → _) (δ w : ℕ → ℝ), 0 ≤ w ∧ (∀ᶠ n in 𝒱, IsTamed X.S (φ <| X.μ ·) (φ (X.p 1)) (φ (X.p 0)) (1 / 3) (2 / 3) (δ n) ∅ (A n) (B n)) ∧
    letI r n f := exc (img (A n) f) (B n)
    Tendsto (fun n => w n * (6 * δ n + |r n (φ (X.p 2)) - r n (φ (X.p 0)) - r n (φ (X.p 1))|)) 𝒱 (𝓝 0) ∧
      ∀ f, X.Γ i • f ∈ X.locals {i} → φ (X.p 2) * f = f → f * φ (X.p 2) = f → Tendsto (fun n => w n * r n f) 𝒱 (𝓝 ‖c (X.Γ i • f)‖)
  upper {t : Finset ℕ} {f : F} : (t, f) ∈ 𝒯 → φ f * φ (X.P t) = φ f → ∃ a : ℕ → F, letI z := Λ (φ <| a ·)
    ‖z‖ ≤ X.wild t (φ f) ∧ (∀ x ∈ X.locals t, c (x * φ f) * z = c (x * φ f)) ∧ ∀ y ∈ ring, φ f * y = 0 → z * c y = 0
  lower {t : Finset ℕ} {f : F} : (t, f) ∈ 𝒯 → φ (X.P t) * φ f = φ f → ∃ z, 1 - X.wild t (φ f) ≤ ‖z‖ ∧ ∀ y ∈ X.locals t, y * φ (X.P t) = y → z * c (φ f * y) = 0

variable [RamanujanBound.IsHard (lin F)] [Saturated F] {𝒯 : Set (Finset ℕ × F)} (count : 𝒯.Countable) (loc : ∀ τ ∈ 𝒯, φ τ.2 ∈ X.locals τ.1)
include count loc

theorem exists_stages (cT : T.Countable) (sT : ∀ i, X.Γ i '' X.S ⊆ T) (dT : ∀ i, Disjoint T (X.Γ i '' (X.S' ∪ X.C))) : ∃ G : ∀ n : ℕ, X.Stage T (.range n) (1 / (n + 1)),
    ∀ {t f}, (t, f) ∈ 𝒯 → (∀ᶠ n : ℕ in atTop, (G n).r * (G n).rank t (φ f) ≤ X.wild t (φ f) + 1 / (n + 1)) ∧
      (f * f = f → Tendsto (fun n => (G n).r * (G n).rank t (φ f)) atTop (𝓝 (X.wild t (φ f)))) := by
  classical
  have := count.to_subtype
  obtain ⟨u, lim⟩ := exists_seq_tendsto (atTop : Filter (Finset 𝒯))
  choose G h using fun n : ℕ => X.exists_stage (κ := {k : u n // k.1.1.1 ⊆ .range n} × Bool) cT sT dT (.range n) (Nat.one_div_pos_of_nat (n := n))
    (fun k => if k.2 ∧ k.1.1.1.1.2 * k.1.1.1.1.2 = k.1.1.1.1.2 then -1 else 1) (·.1.1.1.1.1) (·.1.1.1.1.2) (·.1.2) (fun k => loc _ k.1.1.1.2)
    fun k l => by split_ifs at l with h; exacts [h.2, by linarith]
  refine ⟨G, fun {t f} m => ?_⟩
  have ev := ((lim.eventually_ge_atTop {⟨_, m⟩}).and (tendsto_finset_range.eventually_ge_atTop t)).mono
    (q := fun n : ℕ => ∀ b : Bool, (if b ∧ f * f = f then -1 else 1) * ((G n).r * (G n).rank t (φ f) - X.wild t (φ f)) < 1 / (n + 1))
    fun n k b => (G n).rank_map f ▸ h n (⟨⟨⟨_, m⟩, Finset.singleton_subset_iff.1 k.1⟩, k.2⟩, b)
  simp only [Bool.forall_bool, Bool.false_eq_true, false_and, true_and, ite_false, one_mul] at ev
  exact ⟨ev.mono fun _ k => by linarith [k.1], fun e => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (ev.mono fun _ k => by rw [ite_eq_left e] at k; exact abs_le.2 ⟨by linarith [k.2], k.1.le⟩) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

set_option maxHeartbeats 1000000 in
theorem nonempty_spins (h : X.MiddleSummandSupportedOn O) (cZ : Z.Countable) (dZ : ∀ i, Disjoint Z (X.Γ i '' (X.S ∪ X.S' ∪ X.C))) {𝒱 : Ultrafilter ℕ} (free : 𝒱 ≤ atTop (α := ℕ)) {Λ : (ℕ → U) →+* V}
    (norm : ∀ x, Tendsto (‖x ·‖) 𝒱 (𝓝 ‖Λ x‖)) (smul : ∀ (g : Sym) x, g • Λ x = Λ (g • x)) : Nonempty (X.Spins O Z 𝒱 Λ 𝒯) := by
  have both {A B} (a : A ⊆ X.S ∪ X.S' ∪ X.C) (b : B ⊆ X.S ∪ X.S' ∪ X.C) (d : Disjoint A B) i j : Disjoint (X.Γ i '' A) (X.Γ j '' B) := by
    obtain rfl | n := eq_or_ne i j
    exacts [Set.disjoint_image_of_injective (Equiv.injective _) d, (X.apart n).mono (Set.image_mono a) (Set.image_mono b)]
  have cT := cZ.union (Set.countable_iUnion fun i => (X.code.countable.mono Set.subset_union_left).image (X.Γ i))
  have sT i : X.Γ i '' X.S ⊆ Z ∪ ⋃ i, X.Γ i '' X.S := fun _ m => .inr (Set.mem_iUnion_of_mem i m)
  obtain ⟨G, tests⟩ := X.exists_stages ((count.union (Set.countable_range fun k : ℕ × Fin 3 => ({k.1}, X.Γ k.1 • X.p k.2))).insert (∅, 1))
    (by rintro τ (rfl | m | ⟨k, rfl⟩); exacts [by simp, loc τ m, X.summand_mem (by simp) _]) cT sT fun i =>
      have s : X.S' ∪ X.C ⊆ X.S ∪ X.S' ∪ X.C := Set.union_subset_union_left _ Set.subset_union_right
      .union_left ((dZ i).mono_right (Set.image_mono s)) (Set.disjoint_iUnion_left.2 (both X.subset s (X.code.disjoint.union_right (X.disjoint.mono_left Set.subset_union_left)) · i))
  have large t : ∀ᶠ n in 𝒱, t ⊆ Finset.range n := free (tendsto_finset_range.eventually_ge_atTop t)
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left free
  have same {x y : ℕ → U} (e : ∀ᶠ n in 𝒱, x n = y n) : Λ x = Λ y := eq_of_norm_sub_eq_zero (Λ.map_sub x y ▸ tendsto_nhds_unique (norm _)
    (tendsto_const_nhds.congr' (e.mono fun _ e => by simp [e])))
  let d n := exc (G n).top (G n).bot
  let N n := ⌊(d n)⁻¹⌋₊
  have rd : Tendsto (fun n => (G n).r * d n) 𝒱 (𝓝 1) := by
    have := ((tests (.inl rfl)).2 (mul_one 1)).mono_left free
    rw [wild, power, iInf_of_empty, map_one, img_one] at this
    simpa [d, (G _).dim_eq sT] using this
  have dp : ∀ᶠ n in 𝒱, 0 < d n := (rd.eventually_const_lt one_pos).mono fun n l => pos_of_mul_pos_right l (G n).pos.le
  have Nd : Tendsto (fun n => N n * d n) 𝒱 (𝓝 1) := (tendsto_nat_floor_div_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
    ⟨(squeeze_zero (fun _ => relDim_nonneg₃ ..) (fun n => (relDim_le_realDim ..).trans ((dim_img_le ..).trans_eq (by rw [X.norm_P, Finset.card_range])))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h.small)).mono_left free, dp⟩))).congr fun _ => div_inv_eq_mul ..
  have ratio : Tendsto (fun n => N n / (G n).r) 𝒱 (𝓝 1) := (div_one (1 : ℝ) ▸ Nd.div rd one_ne_zero).congr' (dp.mono fun _ p => mul_div_mul_right _ _ p.ne')
  have scale n x : N n / (G n).r * ((G n).r * x) = N n * x := by rw [← mul_assoc, div_mul_cancel₀ _ (G n).pos.ne']
  have bound {t f a} (m : (t, f) ∈ 𝒯) (l : Tendsto (fun n => N n * (G n).rank t (φ f)) 𝒱 (𝓝 a)) : a ≤ X.wild t (φ f) := le_of_le_of_eq
    (le_of_tendsto_of_tendsto l (ratio.mul (zero.const_add _)) (((tests (.inr (.inl m))).1.filter_mono free).mono fun n l =>
      (scale ..).ge.trans (mul_le_mul_of_nonneg_left l (div_nonneg (Nat.cast_nonneg _) (G n).pos.le)))) (by simp)
  have cD := Set.countable_iUnion fun n => (G n).countable
  obtain ⟨e, inj, new⟩ := Site.exists_new ℕ (cT.union cD)
  have sub : (⋃ i, X.Γ i '' O) ∪ ⋃ n, (G n).D ⊆ _ := Set.union_subset_union_left _ (Set.iUnion_subset fun i => (Set.image_mono h.subset).trans (sT i))
  have lies n := ((G n).lies sT h).imp (·.mono (Set.union_subset_union (Set.iUnion₂_subset_iUnion ..) (Set.subset_iUnion (G · |>.D) n)))
    (·.mono (Set.union_subset_union (Set.iUnion₂_subset_iUnion ..) (Set.subset_iUnion (G · |>.D) n)))
  choose K lK using fun n => exists_corner (img_mono (G n).le) (N := N n) ((mul_le_mul_of_nonneg_right (Nat.floor_le (by simp [d])) (relDim_nonneg₃ ..)).trans inv_mul_le_one)
    ((cT.union cD).mono sub) (lies n).1 (lies n).2 (e := ⟨e, inj⟩) (Set.disjoint_right.2 (by rintro _ ⟨k, rfl⟩ m; exact new k (sub m)))
  obtain ⟨home, range⟩ := exists_range_eq (((cT.union cD).mono sub).union (Set.countable_range e)) ((Set.infinite_range_of_injective inj).mono Set.subset_union_right)
  let k n := (K n).along φ.toRingHom
  replace lK n a : Lies (.range home) ((k n).σ a) ∧ Lies (.range home) ((k n).τ a) := range ▸ (lies_prod.1 (lK n)).imp (φ.lies_iff.2 <| ·.apply a) (φ.lies_iff.2 <| ·.apply a)
  let c : U →+ V := Λ.toAddMonoidHom.comp (AddMonoidHom.pi (k · |>.map))
  have mul {x y z} (e : ∀ᶠ n in 𝒱, (k n).map x * (k n).map y = (k n).map z) : c x * c y = c z := (Λ.map_mul ..).symm.trans (same e)
  have vanish {z : ℕ → U} {y} (e : ∀ᶠ n in 𝒱, (k n).q * z n ∈ along φ.toRingHom (G n).top ∧ y ∈ (G n).ring ∧ (k n).q * (z n * y) ∈ along φ.toRingHom (G n).bot) :
      Λ (fun n => (k n).map (z n)) * c y = 0 := (Λ.map_mul ..).symm.trans <| (same (x := fun n => (k n).map (z n) * (k n).map y) (y := fun _ => 0)
    (e.mono fun n m => ((k n).map_mul m.1 m.2.1.2).symm.trans ((k n).map_eq_zero m.2.2))).trans Λ.map_zero
  have one : c 1 = 1 := by
    have i : c 1 * c 1 = c 1 := mul (.of_forall fun n => by rw [← (k n).map_mul (by rw [mul_one]; exact (k n).mem) (one_mem _), mul_one])
    have r : ‖c 1‖ = 1 := tendsto_nhds_unique (norm _) (Nd.congr fun n => .trans (by
      rw [img_one, exc, ← along_sup, rdim_along_eq, rdim_along_eq]; rfl) ((k n).norm_eq (one_mem _) (one_mem _)).symm)
    simpa using (projects_span i).mul ((eq_of_le_of_realDim_le (le_top (a := V ∙ c 1)) (by simp [realDim_span_singleton, r])).ge (Submodule.mem_top (x := 1)))
  let ring : Subring U := { carrier := {x | ∀ᶠ n in 𝒱, x ∈ (G n).ring}, one_mem' := .of_forall fun _ => one_mem _, zero_mem' := .of_forall fun _ => zero_mem _
                            mul_mem' a b := (a.and b).mono fun _ m => mul_mem m.1 m.2, add_mem' a b := (a.and b).mono fun _ m => add_mem m.1 m.2, neg_mem' a := a.mono fun _ => neg_mem }
  refine ⟨home, fun i _ m => range ▸ .inl (.inl (Set.mem_iUnion_of_mem i m)), ?_, c, ring,
    ⟨one, fun a b => (mul ((a.and b).mono fun n m => ((k n).map_mul (m.1.1 _ (k n).mem) m.2.2).symm)).symm⟩, fun {g} fix x => ?_, fun {x} y a => ?_, fun t => ?_,
    fun {t x} m e => (large t).mono fun n l => (G n).mem_ring sT l m e, fun i => ?_, fun {t f} m e => ?_, fun {t f} m e => ?_⟩
  · have s : Z ∪ ⋃ i, X.Γ i '' (X.S \ O) ⊆ Z ∪ ⋃ i, X.Γ i '' X.S := by gcongr; exact Set.sdiff_subset
    rw [range]
    exact .union_left (.union_left (Set.disjoint_iUnion_left.2 fun i => .union_right ((dZ i).symm.mono_left (Set.image_mono (h.subset.trans X.subset)))
      (Set.disjoint_iUnion_right.2 (both (h.subset.trans X.subset) (Set.sdiff_subset.trans X.subset) Set.disjoint_sdiff_right i)))
      (Set.disjoint_iUnion_left.2 fun n => (G n).disjoint.symm.mono_right s)) (Set.disjoint_left.2 (by rintro _ ⟨k, rfl⟩ m; exact new k (.inl (s m))))
  · replace fix : ∀ s ∈ Set.range home, g s = s := Set.forall_mem_range.2 fun n => congr($fix n)
    refine ⟨(smul ..).trans (congrArg Λ (funext fun n => by simp [Corner.map_apply, Finset.smul_sum, (lK ..).1.fixed fix, (lK ..).2.fixed fix])), fun m => m.mono fun n => ?_⟩
    have f {A} (l : Lies ((⋃ i, X.Γ i '' O) ∪ ⋃ n, (G n).D) A) (k : x ∈ keeping (along φ.toRingHom A)) : g • x ∈ keeping (along φ.toRingHom A) := by
      rw [← l.fixed fun s m => fix s (range ▸ .inl m), ← copy_along]; exact keeps_along (MulSemiringAction.toRingHom _ U g) k
    exact And.imp (f (lies n).1) (f (lies n).2)
  · exact (congrArg Λ (funext fun n => by
      simp [Corner.map_apply, Finset.mul_sum, ← mul_assoc, fun r => (commute_lies (lK n r).2 (Frame.apart_iff.1 a) disjoint_compl_right).eq])).trans (Λ.map_mul ..)
  · refine .trans (same ((large t).mono fun n l => (k n).map_eq.trans (.trans (congrArg ((k n).map <| · * _) ?_) (k n).map_eq.symm))) one
    obtain ⟨a, -, e⟩ := mem_img.1 (along_img.le (k n).mem)
    rw [← e, mul_one, mul_assoc]; exact congrArg _ (X.P_absorb l)
  · let cut n A := (X.Γ i)⁻¹ • img (along φ.toRingHom A) (φ (X.P (.range n \ {i})))
    have eq n {f} (m : X.Γ i • f ∈ X.locals {i}) : exc (img (cut n (G n).A) f) (cut n (G n).B) = (G n).rank {i} (X.Γ i • f) := by
      rw [← exc_smul_smul₂ (X.Γ i), copy_img, smul_inv_smul, smul_inv_smul, img_img, ← (X.commute_P m).eq, ← img_img, (G n).excess_img_img_along_eq sT, img_img]; rfl
    have lim k := ((tests (.inr (.inr ⟨(i, k), rfl⟩))).2 ((X.summand k).smul _).2).mono_left free
    refine ⟨fun n => cut n (G n).A, fun n => cut n (G n).B, fun n => 1 / (n + 1) / (G n).r, (N ·), fun _ => Nat.cast_nonneg _, (large {i}).mono fun n l => ?_, ?_, fun f m a b => ?_⟩
    · simpa only [map_smul, inv_smul_smul, Equiv.Perm.coe_inv, Equiv.symm_image_image] using (((G n).tamed i (l (by simp))).row
        (Lies.mono (X.P_local (s := .range n \ {i})).1 (Set.subset_sdiff.2 ⟨Set.iUnion₂_subset fun i _ => sT i, (X.disjoint_sites (by simp) X.subset).symm⟩)) X.P_idem
        ((G n).local_keeps sT X.P_local) (((X.summand 1).smul _).map φ).1 (((X.summand 0).smul _).map φ).1).smul (X.Γ i)⁻¹
    · convert ratio.mul ((zero.const_mul 6).add (((lim 2).sub (lim 0)).sub (lim 1)).abs) using 2 with n
      · simp only [fun k => eq n (map_smul φ (X.Γ i) _ ▸ X.summand_mem (Finset.mem_singleton_self i) k), map_smul, ← mul_sub, abs_mul, abs_of_pos (G n).pos]
        have := (G n).pos; field_simp
      · have w k : X.wild {i} (φ (X.Γ i • X.p k)) = rdim U (img X.E (φ (X.p k))) / rdim U (img X.E (φ (X.p 2))) := by
          rw [wild, X.power_one, map_smul, ← copy_img, rdim_smul_eq]; simp
        simp only [w, ← sub_div, h.relation]; simp
    replace a : φ (X.P {i}) * X.Γ i • f = X.Γ i • f := by rw [P_one, map_smul, ← smul_mul', a]
    replace b : X.Γ i • f * φ (X.P {i}) = X.Γ i • f := by rw [P_one, map_smul, ← smul_mul', b]
    refine (norm _).congr' ((large {i}).mono fun n l => have r := (G n).mem_ring sT l m b; ((k n).norm_eq r.1 r.2).trans (congrArg _ ?_))
    refine .trans ?_ (eq n m).symm
    rw [← (G n).excess_img_eq_rank sT l b, ← X.P_mul_eq l m a, along_img, img_img]; rfl
  · have mf : φ f ∈ X.locals t := loc (t, f) m
    choose z gen using fun n => (K n).exists_generates (Z := img (G n).A (f * X.P (.range n \ t)))
    replace gen n : (k n).Generates (φ (z n)) (img (along φ.toRingHom (G n).A) (φ f * φ (X.P (.range n \ t)))) := by rw [← map_mul, ← OpHom.coe_toRingHom, ← along_img]; exact (gen n).along _
    have le n (l : t ⊆ .range n) : img (along φ.toRingHom (G n).A) (φ f * φ (X.P (.range n \ t))) ≤ along φ.toRingHom (G n).top := by
      rw [← X.mul_P l e, ← img_img, along_img]; exact img_mono (mem_keeping.1 ((G n).local_keeps sT mf).1)
    refine ⟨fun n => (K n).map (z n), ?_⟩
    rw [show (fun n => φ ((K n).map (z n))) = fun n => (k n).map (φ (z n)) by simp [k, Corner.map_apply]]
    refine ⟨bound m ((norm _).congr' ((large t).mono fun n l => ((gen n).norm_eq (le n l)).trans (congrArg _ ((G n).excess_img_eq_rank sT l e)))),
      fun x mx => (Λ.map_mul ..).symm.trans (same ((large t).mono fun n l => (gen n).mul ?_)),
      fun y my e => vanish (((large t).and my).mono fun n l => ?_)⟩
    · obtain ⟨a, ma, e⟩ := mem_img.1 (along_img.le (k n).mem)
      refine mem_img.2 ⟨_, ((G n).local_keeps sT mx).1 _ (((G n).local_keeps sT (X.P_local (s := .range n))).1 a ma), ?_⟩
      have c : Commute (x * φ f) (φ (X.P (.range n \ t))) := X.commute_P ((X.locals t).mul_mem mx mf)
      have key {p q y : U} (c : Commute (x * y) q) (e : p * q = p) : a * p * x * (y * q) = a * p * (x * y) := by rw [mul_assoc, ← mul_assoc x, c.eq, ← mul_assoc, mul_assoc a, e]
      exact (key c (X.P_absorb Finset.sdiff_subset)).trans (congrArg (· * _) e)
    have mem := Ideal.mul_mem_left _ (k n).q (gen n).1
    refine ⟨le n l.1 mem, l.2, ?_⟩
    obtain ⟨a, -, r⟩ := mem_img.1 mem
    rw [← mul_assoc, ← r, (X.commute_P mf).eq]; simp only [mul_assoc, e, mul_zero, zero_mem]
  have mf : φ f ∈ X.locals t := loc (t, f) m
  choose z gen using fun n => (k n).exists_generates (Z := along φ.toRingHom (G n).top ⊓ pre (along φ.toRingHom (G n).B) (φ f))
  refine ⟨Λ fun n => (k n).map (z n), sub_le_comm.1 (bound m ((Nd.sub (norm _)).congr' ((large t).mono fun n l => ?_))),
    fun y my r => vanish ((large t).mono fun n l => ?_)⟩
  · have := relDim_inf (along φ.toRingHom (G n).top) (pre (along φ.toRingHom (G n).B) (φ f)) (along φ.toRingHom (G n).bot)
    rw [inf_of_le_right (along_img.trans_le ((mem_keeping.1 ((G n).local_keeps sT X.P_local).2).trans (img_le_iff_le_pre.1 (mem_keeping.1 ((G n).local_keeps sT mf).2)))),
      exc, ← along_sup, rdim_along_eq, rdim_along_eq, ← exc] at this
    simp only [(gen n).norm_eq inf_le_left, d, this, ← mul_sub, add_sub_cancel_right]
    rw [← relDim_img_eq_relDim_pre, along_img, img_img, Stage.rank, ← X.P_mul_eq l mf e]; rfl
  have mem := Ideal.mul_mem_left _ (k n).q (gen n).1
  have r := (G n).mem_ring sT l ((X.locals t).mul_mem mf my) (by rw [mul_assoc, r])
  refine ⟨mem.1, r, along_img.ge (mem_img.2 ⟨_, ((G n).local_keeps sT my).2 _ (mem_pre.1 mem.2), ?_⟩)⟩
  obtain ⟨a, -, e⟩ := mem_img.1 (along_img.le (r.1 _ mem.1))
  rw [mul_assoc _ (φ f), ← mul_assoc (k n).q, ← e, mul_assoc]; exact congrArg _ X.P_idem
end GaussianVarieties.Descent.Setting
