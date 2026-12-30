import Gln.GaussianModel.Varieties.Jets.KernelWidth

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Function CategoryTheory Filter

section
variable {k R W : Type} [CommRing k] [CommRing R] {V Y : Variety k} {S T : Blocks} (e : Embedded V S) {e' : Embedded Y T} (f : Map Y V) (ρ : V.A →+* R)

def Coords (N : Y.Mod) (ν : N → W → R) (δ : Y.G) (z : V.A) : Prop := ∃ (ι : Idx) (ψ : ι → (W → R) →+ V.A) (v : ι → N),
  (∀ i a x, ψ i (ρ a • x) = a * ψ i x) ∧ (∀ i, ∃ g ∈ e.cone, v i ∈ N.deg (f.deg g + δ)) ∧
    ∀ g ∈ e.cone, ∀ m ∈ N.deg (f.deg g + δ), ∑ i, f.ring (ψ i (ν m)) • v i = f.ring z • m

variable {e f ρ} {E N H : Y.Mod} {ν : N → W → R} {δ : Y.G} {z w : V.A}

theorem Coords.of_dvd (h : Coords e f ρ N ν δ z) (d : z ∣ w) : Coords e f ρ N ν δ w := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨ι, ψ, v, lin, deg, sum⟩ := h
  exact ⟨ι, fun i => c • ψ i, v, by simp [lin, mul_left_comm], deg, fun g h m k => by simp [mul_smul, ← smul_sum, sum g h m k, mul_comm z]⟩

theorem Coords.stab {ν : N →+ W → R} (h : Coords e f ρ N ν δ z) (inj : Injective f.deg) (smul : ∀ a m, ν (f.ring a • m) = ρ a • ν m) {g δ'} (m : w ∈ V.deg g)
    (c : g ∈ e.cone) (q : f.deg g + δ = δ') : Stab e (w * z) (f.push (N.twist δ')) := by
  obtain ⟨ι, ψ, v, lin, deg, sum⟩ := h
  choose d hd mem using deg
  subst q
  refine stab_push f inj (N.twist _) (fun i => (ψ i).comp ν) (fun i => f.ring w • v i) (fun i a m => (congrArg (ψ i) (smul a m)).trans (lin ..)) hd
    (fun i => N.smul_mem' (f.map_mem m) (mem i)) fun l k n h => ?_
  rw [map_mul, mul_smul, ← sum _ (add_mem k c) n (N.mem_of_eq h (by rw [map_add, add_assoc])), smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm ..

theorem Coords.ker (h : Coords e f ρ N ν δ z) {i : E ⟶ N} {π : N ⟶ H} (s : e'.Short i π) (inj : Injective f.deg) (pos : ∀ g ∈ e.cone, f.deg g ∈ e'.cone)
    (c : δ ∈ e'.cone) (mono : Injective i.hom) (stab : Stab e w (f.push (H.twist δ))) : Coords e f ρ E (fun m => ν (i m)) δ (z * w) := by
  classical
  obtain ⟨ι, ψ, v, lin, deg, sum⟩ := h
  choose d hd mem using deg
  obtain ⟨r, hr⟩ := ((s.twist c).push f pos).retract stab
  let M := f.push (E.twist δ)
  let up {g} (c : g ∈ e.cone) {m} (h : m ∈ N.deg (f.deg g + δ)) : e.above (f.push (N.twist δ)) 0 := ⟨_, mem_above (f.toPush_mem (N.twist δ) ⟨m, h⟩) c⟩
  have val {g} (c : g ∈ e.cone) {m} (h : m ∈ N.deg (f.deg g + δ)) : f.fromPush (N.twist δ) (up c h) = m := f.fromPush_toPush (N.twist δ) _
  let u (j) : M := r (up (hd j) (mem j))
  refine ⟨.of (Σ j, M.degrees (u j)), fun j => ψ j.1, fun j => f.fromPush (E.twist δ) (M.proj j.2 (u j.1)), fun _ => lin _,
    fun j => ⟨j.2, by_contra fun n => M.mem_degrees.1 j.2.2 (e.proj_above (r _).2 (by simpa)), f.fromPush_mem (M.proj_mem ..)⟩, fun g c m h => ?_⟩
  have q : ∑ j, ψ j (ν (i m)) • up (hd j) (mem j) = z • up c (i.map_mem h) := Subtype.ext <| f.fromPush_injective _ inj <| by
    rw [Submodule.coe_sum, map_sum, Submodule.coe_smul, LinearMap.map_smulₛₗ, val c]
    exact .trans (sum_congr rfl fun j _ => by rw [Submodule.coe_smul, LinearMap.map_smulₛₗ, val (hd j)]) (sum g c _ (i.map_mem h))
  have k := congrArg (f.fromPush _) <| hr (up c (i.map_mem h)) (f.fromPush_injective _ inj (by rw [f.fromPush_pushMap, val c, map_zero]; exact s.zero m))
  rw [f.fromPush_pushMap, LinearMap.map_smulₛₗ, val c] at k
  replace q := congrArg ((f.fromPush (E.twist δ)).comp (Submodule.subtype _ ∘ₗ r)) q
  rw [map_sum, LinearMap.map_smulₛₗ] at q
  rw [Fintype.sum_sigma, map_mul, mul_smul, ← mono (k.trans (i.hom.map_smul ..).symm)]
  refine .trans (sum_congr rfl fun j _ => ?_) q
  dsimp only
  rw [LinearMap.map_smulₛₗ, ← smul_sum, ← map_sum, sum_coe_sort _ (M.proj · (u j)), M.sum_proj]; rfl

end

variable {k : Type} [CommRing k] {X : Variety k} {S : Blocks} [e : Embedded X S]

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)
local notation "𝔭" => Map.ring (Variety.fst X (Variety.prod X X))
local notation "𝔮" => Map.ring (Variety.snd X (Variety.prod X X))
local notation "e₂" => Embedded.prod (e := e) (e' := e)

abbrev middle (a : X.G) (E : (X.prod X).Mod) : (X.prod X).Mod := (outer X X).push (((X.snd (X.prod X)).pull E).twist (a, a, a))

variable {J : ℕ → Ideal (X.prod X).A} {a h : X.G} {β : Type} [Fintype β] (b : Module.Basis β k (X.deg (a + a))) {l : ℕ} {E : (X.prod X).Mod}
  (ν : E →ₗ[(X.prod X).A] (Fin l → β) → (X.prod X).A)

def unfold : middle a E →ₗ[(X.prod X).A] (Fin (l + 1) → β) → (X.prod X).A :=
  ⟨((spread b ν).comp ((outer X X).fromPush (((X.snd (X.prod X)).pull E).twist (a, a, a))).toAddMonoidHom).toAddHom,
    fun r ξ => (congrArg (spread b ν) (((outer X X).fromPush _).map_smulₛₗ r ξ)).trans (spread_smul ..)⟩

variable {b ν}

theorem Model.exists_coords (M : Model J b h ν) {z s} (c : Coords e (X.snd X) 𝔶 E ν (a, 0) z) (hs : s ∈ X.deg a) :
    ∃ (ι : Idx) (ψ : ι → ((Fin (l + 1) → β) → (X.prod X).A) →ₗ[(X.prod X).A] (X.prod X).A) (v : ι → E), (∀ i, ∃ g ∈ e.cone, v i ∈ E.deg (a, g + a)) ∧
      ∀ g ∈ e.cone, ∀ m ∈ E.deg (a, g), ∃ c : ι → X.A, (∀ i x, ψ i (spread b ν (𝔭 x • (X.snd _).toPull E m)) = 𝔶 (c i) * 𝔵 x) ∧
        ∑ i, 𝔮 (𝔶 (c i)) • (X.snd (X.prod X)).toPull E (v i) = 𝔮 (𝔶 (s * z)) • (X.snd (X.prod X)).toPull E m := by
  classical
  obtain ⟨ι, ψ, v, lin, deg, sum⟩ := c
  refine ⟨ι, fun i => ∑ w, ∑ p, 𝔶 (ψ i (Pi.single w (𝔵 (b p)))) • .proj (Fin.cons p w), fun i => 𝔶 s • v i,
    fun i => (deg i).imp fun g => .imp_right (E.smul_mem' ((X.snd X).map_mem hs) · (by exact Prod.ext (show 0 + (0 + a) = a by abel) (show a + (g + 0) = g + a by abel))),
    fun g c m hm => ⟨fun i => ψ i (ν m), fun i x => ?_, ?_⟩⟩
  · have : ψ i (ν m) = ∑ w, ∑ p, evalFst (coord b p) (ν m w) * ψ i (Pi.single w (𝔵 (b p))) := by
      conv_lhs => rw [← univ_sum_single (ν m), map_sum]
      simp only [← lin, ← Pi.single_smul, ← map_sum (ψ i) _ (univ (α := β))]
      exact sum_congr rfl fun w _ => congrArg _ ((congrArg _ (sum_evalFst b (M.mem hm w)).symm).trans (map_sum (AddMonoidHom.single (fun _ => (X.prod X).A) w) ..))
    simp only [this, LinearMap.sum_apply, map_sum, sum_mul]
    refine sum_congr rfl fun w _ => sum_congr rfl fun p _ => ?_
    rw [LinearMap.smul_apply, LinearMap.proj_apply, spread_apply, map_mul, smul_eq_mul, mul_left_comm, mul_assoc]; rfl
  · rw [← LinearMap.map_smulₛₗ, map_mul, mul_smul, ← sum g c m (E.mem_of_eq hm (Prod.ext (zero_add a).symm (add_zero g).symm)), smul_sum, map_sum]
    exact sum_congr rfl fun i _ => by rw [← LinearMap.map_smulₛₗ, smul_comm]

theorem Model.coords (M : Model J b h ν) (ha : a ∈ e.cone) {z s s'} (c : Coords e (X.snd X) 𝔶 E ν (a, 0) z) (hs : s ∈ X.deg a) (hs' : s' ∈ X.deg a) :
    Coords e₂ (.id _) (.id _) (middle a E) (unfold b ν) 0 (𝔶 (s * z) * 𝔵 s') := by
  obtain ⟨ι, ψ, v, deg, sum⟩ := M.exists_coords c hs
  choose d hd mem using deg
  let N := ((X.snd (X.prod X)).pull E).twist (a, a, a)
  have mem' (i) : 𝔭 s' • (X.snd _).toPull E (v i) ∈ N.deg ((outer X X).deg (0, d i)) :=
    ((X.snd _).pull E).smul_mem' ((X.fst _).map_mem hs') ((X.snd _).toPull_mem (mem i)) (by rw [outer_deg]; exact Prod.ext (add_comm a 0) (Prod.ext rfl (zero_add _)))
  refine ⟨ι, fun i => (ψ i).toAddMonoidHom, fun i => (outer X X).toPush N _ ⟨_, mem' i⟩, fun i => (ψ i).map_smul,
    fun i => ⟨_, snd_cone _ (hd i), Mod.mem_of_eq _ ((outer X X).toPush_mem ..) (add_zero _).symm⟩, fun g c ξ m => (outer X X).fromPush_injective N outer_injective ?_⟩
  replace m := ((X.snd _).pull E).mem_of_eq (h := (g.1 + a, a, g.2 + a)) ((outer X X).fromPush_mem (N := N) (Mod.mem_of_eq _ m (add_zero g)))
    (by rw [outer_deg]; exact Prod.ext rfl (Prod.ext (zero_add a) rfl))
  rw [map_sum, LinearMap.map_smulₛₗ]
  refine (sum_congr rfl (g := fun i => (outer X X).ring (ψ i (spread b ν ((outer X X).fromPush N ξ))) • 𝔭 s' • (X.snd _).toPull E (v i))
    fun i _ => by rw [LinearMap.map_smulₛₗ, Map.fromPush_toPush]; rfl).trans ?_
  generalize (outer X X).fromPush N ξ = ξ at m
  refine pull_induction m (fun x _ m hm => ?_) fun _ _ a b => by simp only [map_add, add_smul, sum_add_distrib, a, b, smul_add]
  obtain ⟨c, p, q⟩ := sum _ (add_mem (e.mem_cone_prod.1 c).2 ha) m hm
  replace q := congr((𝔭 x * 𝔭 s') • $q)
  rw [smul_sum] at q
  refine .trans (sum_congr rfl fun i _ => ?_) (q.trans ?_)
  · rw [p, outer_mul, smul_smul, smul_smul]; congr 1; ring
  · rw [Map.id_ring, RingHom.id_apply, outer_mul, smul_smul, smul_smul]; congr 1; ring

theorem Model.rows [Base X] (M : Model J b h ν) (ha : a ∈ e.cone) {z s} (c : Coords e (X.snd X) 𝔶 E ν (a, 0) z) (hs : s ∈ X.deg a) (r) :
    Coords e (X.snd X) 𝔶 (middle a E) (unfold b ν) (r, 0) (s * z) := by
  obtain ⟨ι, ψ, v, deg, sum⟩ := M.exists_coords c hs
  obtain ⟨γ, ⟨B⟩⟩ := nonempty_basis X (r + a)
  choose d hd mem using deg
  let N := ((X.snd (X.prod X)).pull E).twist (a, a, a)
  have D (g) : (outer X X).deg ((X.snd X).deg g + (r, 0)) + (a, a, a) = (r + a, a, g + a) := by
    rw [outer_deg]; exact Prod.ext (congrArg (· + a) (zero_add r)) (Prod.ext (zero_add a) (congrArg (· + a) (add_zero g)))
  have mem' (i p) : 𝔭 (B p) • (X.snd _).toPull E (v i) ∈ N.deg ((outer X X).deg ((X.snd X).deg (d i) + (r, 0))) :=
    ((X.snd _).pull E).smul_mem' ((X.fst _).map_mem (B p).2) ((X.snd _).toPull_mem (mem i)) ((Prod.fst_add_snd (r + a, a, d i + a)).trans (D _).symm)
  refine ⟨.of (ι × γ), fun i => (evalFst (coord B i.2)).toAddMonoidHom.comp (ψ i.1).toAddMonoidHom, fun i => (outer X X).toPush N _ ⟨_, mem' i.1 i.2⟩,
    fun i _ _ => (congrArg (evalFst _) ((ψ i.1).map_smul ..)).trans (evalFst_snd ..), fun i => ⟨_, hd i.1, (outer X X).toPush_mem ..⟩,
    fun g c ξ m => (outer X X).fromPush_injective N outer_injective ?_⟩
  replace m := ((X.snd _).pull E).mem_of_eq ((outer X X).fromPush_mem (N := N) m) (D g)
  rw [map_sum, LinearMap.map_smulₛₗ, pair_snd]
  refine (sum_congr rfl (g := fun i : ι × γ => 𝔮 (𝔶 (evalFst (coord B i.2) (ψ i.1 (spread b ν ((outer X X).fromPush N ξ))))) • 𝔭 (B i.2) • (X.snd _).toPull E (v i.1))
    fun i _ => by rw [LinearMap.map_smulₛₗ, Map.fromPush_toPush, pair_snd]; rfl).trans ?_
  generalize (outer X X).fromPush N ξ = ξ at m
  refine pull_induction m (fun x hx m hm => ?_) fun _ _ a b => by simp only [map_add, add_smul, sum_add_distrib, a, b, smul_add]
  obtain ⟨c, p, q⟩ := sum _ (add_mem c ha) m hm
  refine .trans ?_ ((congrArg (𝔭 x • ·) q).trans (smul_comm ..))
  rw [smul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← sum_coord B hx, map_sum, sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [p, evalFst_mul, smul_smul, smul_smul, ring_smul, ring_smul, ring_smul, smul_mul_assoc, smul_mul_assoc, mul_comm]

end GaussianVarieties.Jets
