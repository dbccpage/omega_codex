import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.MatrixUnits
import Gln.GaussianModel.Foundations.Ultralimits.Completeness
import Gln.GaussianModel.FormsAsCovers.HallTheorem.PigeonholePrinciple

noncomputable section

namespace FormsAsCovers.Tuples.Stab
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Maass RamanujanBound

variable {N N' : Lin} {ι : Type} [Fintype ι] {η : ℝ}

def common (Ψ A B : N.Sub (Unit ⊕ Unit)) : N.Sub Unit :=
  (Ψ.comap .fst ⊓ Ψ.comap .snd ⊓ A.comap (.pull (Sum.map .inl .inl)) ⊓ B.comap (.pull (Sum.map .inr .inr))).map (.pull fun _ => .inl (.inl ()))

theorem mem_common {Ψ : N.Sub (Unit ⊕ Unit)} {a b : Op N} {v} :
    v ∈ common Ψ a.graph b.graph ↔ ∃ w, Ψ.Rel v w ∧ Ψ.Rel (fun _ => a (v ())) fun _ => b (w ()) := by
  simp only [common, Lin.Sub.mem_map, mem_inf, Lin.Sub.mem_comap, mem_graph, Mat.pull_app, Lin.Sub.Rel]
  constructor
  · rintro ⟨x, ⟨⟨⟨p, q⟩, e⟩, f⟩, rfl⟩
    refine ⟨fun _ => x (.inl (.inr ())), ?_, ?_⟩
    · convert p using 1; ext (_ | _) <;> rfl
    · convert q using 1; ext (_ | _); exacts [e, f]
  · exact fun ⟨w, p, q⟩ => ⟨Sum.elim (Sum.elim v w) (Sum.elim (fun _ => a (v ())) fun _ => b (w ())), ⟨⟨⟨p, q⟩, rfl⟩, rfl⟩, rfl⟩

variable [Ranked N] [Ranked N']

def err (Ψ : N.Sub (Unit ⊕ Unit)) (A B : ι → N.Sub (Unit ⊕ Unit)) : ℝ :=
  2 * (1 - rk (Ψ.map .fst) + rk (Ψ.comap .inl)) + ∑ i, (1 - rk (common Ψ (A i) (B i)) + 2 * rk (Ψ.comap .inr))

def Near (η : ℝ) (a b : ι → Op N) : Prop := ∃ Ψ, err Ψ (fun i => (a i).graph) (fun i => (b i).graph) < η

variable {a b : ι → Op N}

theorem near_of_nearIso {η'} (h : NearIso η 1 1 a b) (l : η < η') : Near η' a b := by
  obtain ⟨θ, -, h⟩ := h
  have e (a b : Op N) : common θ.graph a.graph b.graph = (θ * a - b * θ).ker := by ext; simp [mem_common, exists_unit_fun, sub_eq_zero]
  have one : ‖(1 : Op N)‖ = 1 := by simp [← Op.rk_range]
  refine ⟨θ.graph, ?_⟩
  simp [err, e, show θ.graph.comap .inl = θ.ker from rfl]; linarith

theorem Near.map (h : Near η a b) (φ : Emb N N') {a' b' : ι → Op N'} (p : ∀ i, (a' i).graph = φ (a i).graph) (q : ∀ i, (b' i).graph = φ (b i).graph) :
    Near η a' b' :=
  h.elim fun Ψ h => ⟨φ Ψ, by simpa only [err, common, p, q, ← φ.map_map, ← φ.map_comap, ← φ.map_inf, φ.rk_eq] using h⟩

theorem Near.eventually (h : Near η a b) {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ n, Ranked (K n)] (Λ : Ultra 𝒰 K N) {a' b' : ∀ n, ι → Op (K n)}
    (p : ∀ i, (a i).graph = Λ.lim fun n => (a' n i).graph) (q : ∀ i, (b i).graph = Λ.lim fun n => (b' n i).graph) : ∀ᶠ n in 𝒰, Near η (a' n) (b' n) := by
  obtain ⟨Ψ, h⟩ := h
  obtain ⟨Ψ, rfl⟩ := Ultra.surjective Λ Ψ
  have t {ι : Type} [Finite ι] {X : ∀ n, (K n).Sub ι} {Y} (e : Λ.lim X = Y) : Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y)) := e ▸ Λ.tendsto_rk _
  refine (Tendsto.eventually_lt_const h (f := fun n => err (Ψ n) (fun i => (a' n i).graph) fun i => (b' n i).graph) ?_).mono fun n h => ⟨_, h⟩
  exact ((((t (by simp)).const_sub 1).add (t (by simp))).const_mul 2).add
    (tendsto_finsetSum _ fun i _ => ((t (by simp [common, p, q])).const_sub 1).add ((t (by simp)).const_mul 2))

theorem le_err {Ψ : N.Sub (Unit ⊕ Unit)} {θ : Op N} (h : θ.graph ⊓ (Ψ.map .fst).comap .fst ≤ Ψ) :
    2 * (1 - ‖θ‖) + ∑ i, ‖θ * a i - b i * θ‖ ≤ err Ψ (fun i => (a i).graph) fun i => (b i).graph := by
  have rel {v} (m : v ∈ Ψ.map .fst) : Ψ.Rel v fun _ => θ (v ()) := h ⟨Op.rel_graph.2 rfl, Lin.Sub.mem_comap.2 (by simpa only [Mat.pull_app] using! m)⟩
  have diff {v w} (m : Ψ.Rel v w) : (fun _ => θ (v ()) - w ()) ∈ Ψ.comap .inr := mem_comap_inr.2 <| by
    unfold Lin.Sub.Rel; convert sub_mem (rel (mem_map_fst.2 ⟨w, m⟩)) m using 1; ext (_ | _) <;> simp
  have key (X Y : N.Sub Unit) : rk X + rk Y ≤ 1 + rk (X ⊓ Y) := by linarith [rk_sup_add_inf X Y, rk_le_one (X ⊔ Y)]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · have : rk (Ψ.map .fst ⊓ θ.ker) ≤ rk (Ψ.comap .inl) := rk_mono fun v m => mem_comap_inl.2 (by simpa only [Op.mem_ker.1 m.2] using! rel m.1)
    linarith [key (Ψ.map .fst) θ.ker, θ.rk_ker]
  · set D := common Ψ (a i).graph (b i).graph; set c := θ * a i - b i * θ with hc
    have : img c D ≤ Ψ.comap .inr ⊔ img (-b i) (Ψ.comap .inr) := img_le_iff.2 fun v m => by
      obtain ⟨w, p, q⟩ := mem_common.1 m
      exact mem_pre.2 (Lin.Sub.mem_sup.2 ⟨_, diff q, fun _ => _, mem_img.2 ⟨_, diff p, rfl⟩, by ext; simp [hc]⟩)
    linarith [(rk_mono this).trans (rk_sup_le ..), rk_ker_add_img c D, rk_mono (inf_le_right : D ⊓ c.ker ≤ _), c.rk_ker, rk_ker_add_img (-b i) (Ψ.comap .inr),
      rk_nonneg (Ψ.comap .inr ⊓ (-b i).ker)]

end FormsAsCovers.Tuples.Stab
