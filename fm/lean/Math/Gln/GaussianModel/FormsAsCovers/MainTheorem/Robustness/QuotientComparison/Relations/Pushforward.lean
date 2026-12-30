import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.PolytopeVertices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.RelationInLimit

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter RamanujanBound Tests.Filtration Covers
open Summit.Model Summit.Model.Over
open Summit.Transport (ground)

noncomputable section

variable {P P' ι : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {H : (convex P).Convex} {H' : (convex P').Convex} {a b p Z : Deg H}
  {θ δ ε : ℝ} {𝓑 : Set ℝ}

section

variable {Y : X.Over} {M N : ι → Y.Mod H} (u : ∀ j, M j ⟶ N j) {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)}

def along (a : Deg H) : (total M).obj a →ₗ[Y.Cᵐᵒᵖ] (total N).obj a := .piMap fun j => ((u j).app a).hom

theorem along_mul (s v) : along u b (Over.mul (total M) a b s v) = Over.mul (total N) a b s (along u a v) :=
  funext fun j => (congrArg ((u j).app b) (mul_total v j)).trans ((map_mul_apply (u j) _).trans (mul_total (along u a v) j).symm)

variable {u}

theorem Obeys.comap {R f} (h : Obeys p R θ δ a b f) : Obeys p (fun a => (R a).comap (along u a)) θ δ a b f := fun e σ q r => by
  grw [← h r, Rk.map_left, Rk.map_left]
  exact gauge_le Rk (along u (a - e)) fun v m => ⟨(congrArg (· ∈ R a) (along_mul u σ v)).mp m, (congrArg (· ∈ R b) (along_mul u q v)).mpr⟩

theorem off_pi [Fintype ι] {Λ : Type} [Ring Λ] (ℓ : Gauge Λ) {V W : ι → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module Λ (V j)] [∀ j, AddCommGroup (W j)] [∀ j, Module Λ (W j)]
    (f : ∀ j, V j →ₗ[Λ] W j) : Exact.off ℓ (.piMap f) ≤ ∑ j, Exact.off ℓ (f j) := by
  simp only [Exact.off, Finset.sum_add_distrib, ← ℓ.pi]
  exact add_le_add (ℓ.mono (fun v z j _ => congrFun z j) fun v z => funext (z · trivial))
    (ℓ.mono (fun _ _ _ _ => trivial) fun v z => ⟨(z · trivial |>.choose), funext (z · trivial |>.choose_spec)⟩)

section

variable [Fintype ι] {K : ℝ} (null : ∀ j a, In (K + 1) p a → Exact.off Rk ((u j).app a).hom = 0) (cp : Cvx p)
include null cp

theorem Obeys.along {f} (h : Obeys p R θ δ a b f) (one : θ ≤ 1) (c : In K p a) : Obeys p (fun a => (R a).map (along u a)) θ δ a b f := fun e σ q r => by
  have zero {a} m := add_eq_zero.1 (nonpos_iff_eq_zero.1 ((off_pi Rk _).trans_eq (Finset.sum_eq_zero fun j _ => null j a m)))
  have top : Rk ⊤ (Link.along u (a - e)).range = 0 := (zero (a := a - e) (c.add (In.of (.of r.1) ((Cvx.of r.2).add (cp.smul (sub_nonneg.2 one))).congr).neg).congr).2
  have ker : Rk (Link.along u a).ker ⊥ = 0 := (zero (c.mono cp (by simp))).1
  set A := ((R a).map (Link.along u a)).comap (Over.mul (total N) (a - e) a σ).hom
  have : Rk (A.comap (Link.along u _)) ((R a).comap (Over.mul (total M) (a - e) a σ).hom) ≤ 0 := by
    grw [← ker, ← Rk.anti_right (bot_le (a := R a)), ← Rk.self_sup _ (R a), ← Submodule.comap_map_eq]
    exact gauge_le Rk (Over.mul (total M) (a - e) a σ).hom fun v m => ⟨(congrArg (· ∈ (R a).map (Link.along u a)) (along_mul u σ v)).mpr m, id⟩
  replace this : Rk A (((R a).comap (Over.mul (total M) (a - e) a σ).hom).map (Link.along u _)) ≤ 0 := by
    grw [Rk.triangle _ ((A.comap (Link.along u _)).map (Link.along u _)), Rk.map_le, this, Submodule.map_comap_eq, Rk.inf_self, Rk.mono_left (le_top (a := A)), top, add_zero]
  refine (Rk.triangle ..).trans ((add_le_add ((Rk.map_le ..).trans this) (le_trans (Rk.mono_left ?_) ((Rk.map_le ..).trans (h r)))).trans_eq (zero_add _))
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, along_mul u q v⟩

theorem Tied.along {𝓕} (h : Tied R p Z 𝓕 𝓑 ε a) (c : ∀ b ∈ 𝓑, In K p (a + b • Z)) : Tied (M := N) (fun a => (R a).map (along u a)) p Z 𝓕 𝓑 ε a := by
  refine ⟨fun b m j => (Exact.projectionDefect_map_le (G := Rk) (f := fun j => ((u j).app _).hom)).trans ?_, fun b m b' m' l δ y => ?_⟩
  · rw [null j _ ((c b m).mono cp (by simp)), add_zero]; exact h.1 b m j
  obtain ⟨θ, pos, k⟩ := h.2 b m b' m' l δ y
  exact ⟨min θ 1, lt_min pos one_pos, k.mono fun f k => Obeys.along null cp (fun _ _ _ r => k (ratio_mono r cp inf_le_left)) inf_le_right (c b m)⟩

theorem Tied.comap {R 𝓕} (h : Tied (M := N) R p Z 𝓕 𝓑 ε a) (c : ∀ b ∈ 𝓑, In K p (a + b • Z)) : Tied (M := M) (fun a => (R a).comap (Link.along u a)) p Z 𝓕 𝓑 ε a :=
  ⟨fun b m j => (Exact.projectionDefect_comap_le (G := Rk) (f := fun j => ((u j).app _).hom)).trans (by
    rw [Finset.sum_eq_zero fun j _ => null j _ ((c b m).mono cp (by simp)), mul_zero, add_zero]; exact h.1 b m j),
    fun b m b' m' l δ y => (h.2 b m b' m' l δ y).imp fun _ => .imp_right (·.mono fun _ => .comap)⟩

end

theorem alike_of_tied {M : Bool → Y.Mod H} {R Q 𝓕 J 𝓣} (h : ∀ t ∈ 𝓣, Tied (M := M) R p Z (fun e => (𝓕 e).map (ground Y <| move J ·)) 𝓑 ε (t • Q)) : Alike p Q Z 𝓕 J 𝓣 𝓑 ε M R :=
  ⟨fun t m => (h t m).1, fun t m => (h t m).2⟩

end

variable {K F F' : Type} [OpField K] [Algebra ℚ K] [OpField F] [Consts K F] [HasPoints K F] [OpField F'] [Consts K F'] [HasPoints K F'] {pull : (P → ℝ) → P' → ℝ} {f : X.Hom X' pull}
  {c : Change X.k X.F K F} {c' : Change X'.k X'.F K F'} (e : f.Extends c c') (dom : pull H.1 ∈ Deg H') (o : Deg H')

local notation "𝐘" => Summit.Model.Over.mk (X := X) K F c
local notation "𝐙" => Summit.Model.Over.mk (X := X') K F' c'

abbrev pullFn : (𝐘).Fn →ₒ (𝐙).Fn := UltraPower.map late (UltraPower.map late e.hom)

theorem pullFn_fn (s) : pullFn e ((𝐘).fn s) = (𝐙).fn (e.ring s) := UltraPower.map_mk ..

theorem pullFn_ground (s) : pullFn e (ground 𝐘 s) = ground 𝐙 (f.change.hom s) :=
  (pullFn_fn e _).trans (congrArg (𝐙).fn (funext fun _ => (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => e.comm s))))

abbrev pushed (M : (𝐙).Mod H') : (𝐘).Mod H := (e.map dom).res (M.twist o)

variable {M : ι → (Summit.Model.Over.mk (X := X') K F' c').Mod H'} {p' : Deg H'}

def pushedRel (R : ∀ a, Submodule (𝐙).Cᵐᵒᵖ ((total M).obj a)) (a : Deg H) : Submodule (𝐘).Cᵐᵒᵖ ((total (pushed e dom o <| M ·)).obj a) := R (f.isPull.deg dom a + o)

variable {e dom o}

theorem mul_pushed {s} (m : s ∈ (𝐘).all.sec ↑(b - a)) :
    (Over.mul (total (pushed e dom o <| M ·)) a b s).hom = (Over.mul (total M) (f.isPull.deg dom a + o) (f.isPull.deg dom b + o) (e.ring s)).hom :=
  LinearMap.ext fun v => funext fun j => (mul_total v j).trans (.trans congr($(((e.map dom).res_act _ m).trans (mul_twist (M j) _)) (v j)) (mul_total (M := M) v j).symm)

theorem Obeys.pushed {R x} (h : Obeys (M := total M) p' R θ δ (f.isPull.deg dom a + o) (f.isPull.deg dom b + o) (pullFn e x)) (cv : Cvx (p' - f.isPull.deg dom p)) (z : 0 ≤ θ) :
    Obeys p (pushedRel e dom o R) θ δ a b x := fun g σ q r => by
  have n : Cvx (f.isPull.deg dom (θ • p - g)) := f.isPull.convex r.2
  have m : e.ring q ∈ (𝐙).all.sec (f.isPull.deg dom (b - a + g)) := e.mem_sec r.num
  simp only [map_sub, map_add, map_smul] at n m
  have := h (e := f.isPull.deg dom g) ⟨f.isPull.convex r.1, (n.add (cv.smul z)).congr, e.mem_sec r.den, by rwa [add_sub_add_right_eq_sub], by rw [← pullFn_fn, norm_map]; exact r.rank,
    by rw [← pullFn_fn e σ, ← pullFn_fn e q, ← map_mul, ← map_sub, norm_map]; exact r.near⟩
  rw [add_sub_right_comm, ← map_sub] at this
  rwa [mul_pushed (s := σ) (by simpa using r.den), mul_pushed (s := q) (by rw [← sub_add]; exact r.num)]

theorem Tied.pushed {R 𝓕 𝓕'} (h : Tied (M := M) R p' (f.isPull.deg dom Z) 𝓕' 𝓑 ε (f.isPull.deg dom a + o)) (cv : Cvx (p' - f.isPull.deg dom p))
    (t : ∀ b ≥ 0, Tendsto (pullFn e) (𝓕 b) (𝓕' b)) : Tied (pushedRel e dom o R) p Z 𝓕 𝓑 ε a := by
  have eq (b : ℝ) : f.isPull.deg dom a + o + b • f.isPull.deg dom Z = f.isPull.deg dom (a + b • Z) + o := by rw [map_add, map_smul, add_right_comm]
  refine ⟨fun b m j => ?_, fun b m b' m' l δ z => (h.2 b m b' m' l δ z).imp fun θ k => ⟨k.1, ((t _ (sub_nonneg.2 l)).eventually k.2).mono fun x h => .pushed ?_ cv k.1.le⟩⟩
  · have := h.1 b m j; rwa [eq] at this
  · rwa [eq, eq] at h

end

end FormsAsCovers.Summit.Robustness.Link
