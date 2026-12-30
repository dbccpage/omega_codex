import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Endomorphisms
import Gln.GaussianModel.Foundations.Sites.Packing
import Gln.GaussianModel.Foundations.Limit.OptimalDegree

noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology Lin.Sub Lin.Map Function Equiv
open TestsBoundedBy (move even odd)

abbrev Placement := Site → ℕ

def apart : Filter Placement := ⨅ F : Finset Site, 𝓟 {p | Set.InjOn p F}

theorem eventually_apart {P : Placement → Prop} : (∀ᶠ p in apart, P p) ↔ ∃ F : Finset Site, ∀ p, Set.InjOn p F → P p :=
  (hasBasis_iInf_principal (s := fun F : Finset Site => {p : Placement | Set.InjOn p F})
    (Antitone.directed_ge fun _ _ l _ h => Set.InjOn.mono (Finset.coe_subset.2 l) h)).eventually_iff.trans (by simp)

theorem eventually_injOn (F : Finset Site) : ∀ᶠ p in apart, Set.InjOn p F := eventually_apart.2 ⟨F, fun _ => id⟩

variable (L : Lin) [World L]

theorem exists_units (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : ∃ U : ι → ι → End L, (∀ i j, Size (U i j) 0) ∧ ∑ i, U i i = 1 ∧
    (∀ i j k l, U i j * U k l = if j = k then U i l else 0) ∧ ∀ i, rk (U i i).range ≤ (Fintype.card ι : ℝ)⁻¹ := by
  obtain ⟨Φ, P, n⟩ := World.exists_packing (L := L) ι
  choose f h using P.packs.target
  let u : L.Map Unit ι := ⟨f, Φ.relSymm, fun y x => Iff.trans (b := Sum.elim x y ∈ Φ) (by simp [Lin.Sub.Rel, relSymm])
    ⟨fun m => (P.packs.eq_iff (h y) m).2 rfl, (· ▸ h y)⟩⟩
  have mem {x y} : u y = x ↔ Sum.elim x y ∈ Φ := ⟨(· ▸ h y), fun m => (P.packs.eq_iff (h y) m).2 rfl⟩
  clear_value u
  have inj : Injective u := fun x y e => (P.packs.eq_iff (mem.1 e) (mem.1 rfl)).1 rfl
  have k : Neutral.HasMap u := by rw [Class.HasMap, show u.graph = Φ.relSymm by ext; simp [Lin.Map.mem_graph, mem, relSymm]]; exact Neutral.comap n
  have base y := mem_pow.1 ((P.packs.source (u y)).1 ⟨y, mem.1 rfl⟩)
  have ex (i j : ι) : ∃ U : End L, Neutral.HasMap U ∧ ∀ y, u (U y) = fun l => if l = i then u y j else 0 := by
    choose g e using fun y => (P.packs.source fun l => if l = i then u y j else 0).2 (mem_pow.2 fun l => by split <;> simp [base])
    let m : Mat ι ι := .of fun x l => if l = i then x j else 0
    let R := (u.prod u).preimage (relOfMat m)
    have r x y : Sum.elim x y ∈ R ↔ g x = y := by rw [← inj.eq_iff, mem.2 (e x)]; simp [R, relOfMat, sub_eq_zero, m]
    refine ⟨⟨g, R, r⟩, ?_, fun y => mem.2 (e y)⟩
    rw [Class.HasMap, show Lin.Map.graph ⟨g, R, r⟩ = R from Lin.Sub.ext fun x =>
      Lin.Map.mem_graph.trans ((r ..).symm.trans (by congr! 1; exact Sum.elim_comp_inl_inr x))]
    exact (k.prod k).preimage (Neutral.comap Neutral.bot)
  choose U n e using ex
  refine ⟨U, fun i j => size_zero.2 (n i j), Lin.Map.ext fun y => inj (by ext; simp [e]),
    fun i j k l => Lin.Map.ext fun y => inj (by ext; split <;> simp [e, *]), fun i => ?_⟩
  rw [← Nat.card_eq_fintype_card, ← P.rk_base, ← rk_image_eq u _ inj]
  refine le_trans (rk_mono ?_) (rk_map_le (.of fun x l => if l = i then x () else 0) _)
  rw [image_le_iff, image_le_iff]
  exact fun y _ => mem_preimage.2 (mem_preimage.2 ⟨_, base y i, by simp [e]⟩)

theorem exists_matrices (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : ∃ Φ : Matrix ι ι (End L) →+* End L,
    (∀ a D, (∀ i j, Size (a i j) D) → Size (Φ a) D) ∧ ∀ a r, (∀ i, rk (Lin.Map.range (a i)) ≤ r) → rk (Φ (.diagonal a)).range ≤ r := by
  obtain ⟨U, n, one, mul, le⟩ := exists_units L ι
  let μ := (move (L := L) even).onEnd Unit
  let ν := (move (L := L) odd).onEnd Unit
  have ind {ι : Type} [Finite ι] (X Y : L.Sub ι) : Indep (move even X) (move odd Y) := On.indep (on_move ..) (on_move ..) (by simp [Set.disjoint_left])
  have comm a b : Commute (μ a) (ν b) := commute_of_indep (by simpa [μ, ν] using ind a.graph b.graph)
  refine ⟨.mk' ⟨⟨fun a => ∑ i, ∑ j, ν (a i j) * μ (U i j), ?_⟩, fun a b => ?_⟩ (fun a b => show ∑ i, _ = ∑ i, _ + ∑ i, _ by
    simp [add_mul, Finset.sum_add_distrib]),
    fun a D h => .sum fun i _ => .sum fun j _ => (size_move _ (h i j)).mul (size_move _ (n i j)), fun a r h => ?_⟩
  · simp [Matrix.one_apply, ← map_sum, one]
  · simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, (comm _ _).mul_mul_mul_comm, ← μ.map_mul, mul, Matrix.mul_apply, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; simp [apply_ite μ]
  have k i : rk (ν (a i) * μ (U i i)).range ≤ (Fintype.card ι : ℝ)⁻¹ * r := by
    refine (rk_mono (b := move even (U i i).range ⊓ move odd (a i).range) (le_inf ?_ ?_)).trans ?_
    · rw [← (comm ..).eq, mul_eq_comp, Lin.Map.range, image_comp]; simpa [μ] using image_mono (μ (U i i)) le_top
    · rw [mul_eq_comp, Lin.Map.range, image_comp]; simpa [ν] using image_mono (ν (a i)) le_top
    · rw [(ind ..).rk_inf, Emb.rk_eq, Emb.rk_eq]; exact mul_le_mul (le i) (h i) (by simp) (by simp)
  have sum (f : ι → End L) (s : Finset ι) : rk (∑ i ∈ s, f i).range ≤ ∑ i ∈ s, rk (f i).range :=
    Finset.le_sum_of_subadditive (fun f : End L => rk f.range) (by simp) (fun _ _ => rk_image_add_le ..) s f
  simpa [Matrix.diagonal_apply, apply_ite ν, RingHom.mk'] using (sum _ .univ).trans (Finset.sum_le_sum fun i _ => k i)

theorem exists_induced (F : Finset Site) : ∃ (d : (Placement → End L) →+* End L) (θ : Perm Site → End L),
    (∀ a D, (∀ p, Size (a p) D) → Size (d a) D) ∧ (∀ (a : Placement → End L) r, (∀ p, Set.InjOn p F → rk (a p).range ≤ r) → rk (d a).range ≤ r) ∧
      (∀ σ, Size (θ σ) 0) ∧ θ 1 = 1 ∧ (∀ σ τ : Perm Site, (∀ s ∉ F, σ s = s) → θ (σ * τ) = θ σ * θ τ) ∧
        ∀ σ a, θ σ * d a = d (fun p => a (p ∘ σ)) * θ σ := by
  classical
  let G := {σ : Perm Site // ∀ s ∉ F, σ s = s}
  have : Fintype G := .ofEquiv _ (Perm.subtypeEquivSubtypePerm (· ∈ F))
  have : Nonempty G := ⟨1, by simp⟩
  obtain ⟨Φ, size, rank⟩ := exists_matrices L G
  obtain ⟨p, inj⟩ := Set.countable_iff_exists_injOn.1 F.countable_toSet
  refine ⟨Φ.comp ((Matrix.diagonalRingHom G _).comp (RingHom.pi fun σ => Pi.evalRingHom _ (p ∘ σ.1))),
    fun σ => Φ (.of fun i j => if i.1 * σ = j.1 then 1 else 0), fun a D h => size _ _ fun i j => ?_,
    fun a r h => rank _ _ fun σ => h _ (inj.comp σ.1.injective.injOn fun s m => by_contra fun n => n ?_), fun σ => size _ _ fun i j => ?_, ?_,
    fun σ τ h => ?_, fun σ a => ?_⟩
  · show Size (if _ then _ else _) _; split; exacts [h _, .zero]
  · rwa [σ.1.injective (σ.2 _ n)]
  · show Size (if _ then _ else _) _; split; exacts [.one (by simp), .zero]
  · refine (congrArg Φ (Matrix.ext fun i j => ?_)).trans Φ.map_one; simp [Matrix.one_apply, Subtype.ext_iff, G]
  · rw [← Φ.map_mul]; refine congrArg Φ (Matrix.ext fun i j => ?_)
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1 * σ, fun s m => by simp [h s m, i.2 s m]⟩ (fun k _ n => by
      exact mul_eq_zero_of_left (ite_eq_right_iff.2 fun e => (n (Subtype.ext e.symm)).elim) _) (by simp)]
    simp [mul_assoc]
  · simp only [RingHom.comp_apply, ← Φ.map_mul]; refine congrArg Φ (Matrix.ext fun i j => ?_)
    by_cases e : i.1 * σ = j.1; simp [← e, Function.comp_assoc]; simp [e]

structure Link (K : Lin) where
  To : (Placement → End L) → End K → Prop
  one : To (fun _ => 1) 1
  mul {a b f g} : To a f → To b g → To (fun p => a p * b p) (f * g)
  sub {a b f g} : To a f → To b g → To (fun p => a p - b p) (f - g)
  eq {a b f g} : To a f → To b g → (∀ᶠ p in apart, a p = b p) → f = g

structure DivHom (L K : Lin) [Ranked L] [Degrees L] [Ranked K] [Degrees K] where
  div : L.Div →ₗ[ℝ] K.Div
  div_inf (D E) : div (D ⊓ E) = div D ⊓ div E
  divisorDegree_div (D) : ddeg (div D) = ddeg D

structure Hidden (K : Lin) [Ranked K] [Degrees K] extends Link L K, DivHom L K where
  exists_to {a : Placement → End L} {D} : (∀ p, Size (a p) D) → ∃ f, To a f ∧ Size f (div D)
  rank {a f r} : To a f → (∀ᶠ p in apart, rk (a p).range ≤ r) → rk f.range ≤ r
  θ : Perm Site → End K
  size_θ (σ) : Size (θ σ) 0
  θ_one : θ 1 = 1
  θ_mul {σ : Perm Site} (τ) {F : Finset Site} : (∀ s ∉ F, σ s = s) → θ (σ * τ) = θ σ * θ τ
  conj {σ : Perm Site} {a f g} : To a f → To (fun p => a (p ∘ σ)) g → θ σ * f = g * θ σ

theorem exists_hidden : ∃ (K : Lin) (_ : Ranked K) (_ : Degrees K), Nonempty (Hidden L K) := by
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset Site))
  obtain ⟨K, _, _, Λ, lim, -⟩ := Limit.exists 𝒰 (fun _ => L) fun _ => one_pos
  choose d θ size rank sθ one mul conj using exists_induced L
  choose v term using fun D : L.Div => Λ.exists_div (fun _ => D) (.of_forall fun _ => le_rfl)
  let div : L.Div →ₗ[ℝ] K.Div := ⟨⟨v, fun _ _ => Λ.div_ext (by simp [term])⟩, fun _ _ => Λ.div_ext (by simp [term])⟩
  have ex {a : Finset Site → End L} {D} (h : ∀ F, Size (a F) D) : ∃ f, ToMap Λ a f ∧ Size f (div D) := by
    simp only [size_iff, deg, sub_nonneg] at h ⊢
    obtain ⟨G, t⟩ := lim (X := fun F => (a F).graph) (.of_ht_le (C := ddeg |D|) (.of_forall fun F => ⟨(h F).1, by
      simpa [vol_zero] using (h F).2.trans (le_of_abs_le (by
        simpa [vol_zero] using abs_vol_sub_vol_le_sum (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => D) (a F).graph))⟩))
    obtain ⟨f, t⟩ := exists_toMap t
    refine ⟨f, t, Limit.To.ht_le_of_tendsto t (.of_forall fun F => ?_) (Λ.tendsto_vol _ t)⟩
    rw [div_one, div_one]; convert h F with (_ | _) <;> simp [div, term]
  choose Θ t s using fun σ => ex (sθ · σ)
  have ev {P : Placement → Prop} (h : ∀ᶠ p in apart, P p) : ∀ᶠ F : Finset Site in 𝒰, ∀ p, Set.InjOn p F → P p :=
    let ⟨F, h⟩ := eventually_apart.1 h; ((eventually_ge_atTop F).filter_mono le).mono fun _ l p i => h p (i.mono l)
  exact ⟨K, ‹_›, ‹_›, ⟨{
    To a := ToMap Λ (d · a)
    one := by simpa [← Pi.one_def] using ToMap.one
    mul h k := by convert h.comp k; exact map_mul (d _) _ _
    sub h k := by convert h.sub k; exact map_sub (d _) _ _
    eq {a b _ _} h k e := h.eq k ((ev e).mono fun F e => graph_injective (dist_le_zero.1 (by
      rw [dist_graph, ← map_sub]; linarith [rank F (a - b) 0 fun p i => by simp [e p i]])))
    div
    div_inf D E := show v (D ⊓ E) = v D ⊓ v E from Λ.div_ext fun n => by rw [Λ.term_inf, term, term, term]
    divisorDegree_div D := tendsto_nhds_unique (Λ.tendsto_divisorDegree (div D)) (by simp [div, term])
    exists_to h := ex (size · _ _ h)
    rank h e := le_of_tendsto (h.image Λ.to_top).tendsto_rk ((ev e).mono (rank · _ _))
    θ := Θ
    size_θ σ := map_zero div ▸ s σ
    θ_one := (t 1).eq .one (.of_forall one)
    θ_mul τ F h := (t _).eq ((t _).comp (t τ)) (((eventually_ge_atTop F).filter_mono le).mono fun _ l => mul _ _ _ fun s m => h s (mt (@l s) m))
    conj h k := ((t _).comp h).eq (k.comp (t _)) (.of_forall (conj · _ _)) }⟩⟩

end GaussianFoundations.Motives.Split
