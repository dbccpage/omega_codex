import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.Shtukas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Graph Filter Set Counted Diagonal.True
open Grand.Variety (emb late)

section
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

theorem onLine_eq {φ : X.F →ₒ X.F} {ψ : X.line.F →ₒ X.line.F} (a : ∀ s, ψ (old X s) = old X (φ s)) (b : ∀ q, ψ (new X q) = new X q) : ψ = onLine φ :=
  OpHom.ext (Fibred.line_ext _ ψ (onLine φ) (fun q => (b q).trans ((onLine_spec _).2 q).symm) fun s => (a s).trans ((onLine_spec _).1 s).symm)

theorem onLine_comp (φ ψ : X.F →ₒ X.F) : onLine (φ.comp ψ) = (onLine φ).comp (onLine ψ) :=
  .symm (onLine_eq (fun s => (congrArg (onLine φ) ((onLine_spec ψ).1 s)).trans ((onLine_spec φ).1 _)) fun q => (congrArg (onLine φ) ((onLine_spec ψ).2 q)).trans ((onLine_spec φ).2 q))

theorem onLine_id : onLine (.id X.F) = .id _ := (onLine_eq (fun _ => rfl) fun _ => rfl).symm

end

variable {P κ : Type} {d : ℕ} [Meets d P] {W : Counted P} (A₀ A : W.Atlas) (f : W.Hom W.toSource) {ρ : P → P}

structure EventuallyMapsCharts : Prop where
  le (k) : (Far.Halves.same W).Maps (A₀.piece k) (A.piece k)
  maps : ∀ᶠ k in atTop, f.Maps (A₀.piece k) (A.piece k)
  each (m) : ∃ k, f.Maps (A₀.piece m) (A.piece k)

theorem eventually_eventuallyMapsCharts [Countable κ] (f : κ → W.Hom W.toSource) : ∀ᶠ A in W.aligned, ∀ g, EventuallyMapsCharts A₀ A (f g) := by
  classical
  choose s S count h using fun g k => (f g).exists_maps (A₀.piece k)
  obtain ⟨t, top⟩ := exists_seq_tendsto (atTop : Filter (Finset (κ × ℕ)))
  have : ∀ᶠ A in W.aligned, ∀ k, ∀ x ∈ t k, ∀ m ∈ ({x.2, k} : Finset ℕ), (f x.1).Maps (A₀.piece m) (A.piece k) :=
    ⟨fun k => (t k).biUnion fun x => .biUnion {x.2, k} (s x.1), (W.eventually_narrows (countable_iUnion fun g => countable_iUnion (count g))).mono fun A narrows mem k x i m j =>
      h _ _ _ (fun _ l => mem k _ (Finset.mem_biUnion.2 ⟨x, i, Finset.mem_biUnion.2 ⟨m, j, l⟩⟩)) ((narrows k).mono (subset_iUnion₂ (s := S) x.1 m))⟩
  filter_upwards [this, A₀.eventually_maps (Far.Halves.same W)] with A all le g
  have mem (m) : ∀ᶠ k in atTop, (g, m) ∈ t k := (top.eventually_ge_atTop {(g, m)}).mono fun _ => Finset.singleton_subset_iff.1
  exact ⟨le, (mem 0).mono fun k i => all k _ i k (by simp), fun m => (mem m).exists.imp fun k i => all k _ i m (by simp)⟩

variable (ρ) in
structure IsMove : Prop where
  const (a) : f.change.hom (emb W.K _ a) = emb W.K _ a
  convex {u} : IsConvex u → IsConvex (u ∘ ρ)
  val (p ψ) : W.val p (f.exp ψ) = W.val (ρ p) ψ
  bound : ∃ C > 0, ∀ p, weak (ρ p) ≤ C * weak p

theorem isMove_same : IsMove (Far.Halves.same W) id := ⟨fun _ => by rw [Far.Halves.same_hom]; rfl, id, fun _ _ => rfl, 1, one_pos, fun _ => (one_mul _).ge⟩

variable {A₀ A f}

theorem IsMove.j (m : IsMove f ρ) (a) : f.change.j a = a := OpHom.injective _ ((f.change.const a).symm.trans (m.const a))

namespace EventuallyMapsCharts
variable (h : EventuallyMapsCharts A₀ A f)
include h

theorem same : EventuallyMapsCharts A₀ A (Far.Halves.same W) := ⟨h.le, .of_forall h.le, fun m => ⟨m, h.le m⟩⟩

variable (m : IsMove f ρ)
include m

theorem exists_hom : ∃ g : A₀.model.EventualHom A.model (· ∘ ρ), (∀ k, f.Maps (A₀.piece k) (A.piece k) → g.change k = f.change) ∧ ∀ k a, (g.change k).j a = a := by
  have this (k) : ∃ (c : Change A.model.k A.model.F A.model.k A.model.F) (e : A₀.model.E k →+ A.model.E k), (A₀.model.chart k).Maps (A.model.chart k) c.hom e ∧ (∀ a, c.j a = a) ∧
      (f.Maps (A₀.piece k) (A.piece k) → c = f.change ∧ ∀ ψ, (A.model.val k · (e ψ)) = (A₀.model.val k · ψ) ∘ ρ) := by
    by_cases l : f.Maps (A₀.piece k) (A.piece k)
    exacts [⟨_, l.exp, l.chart, m.j, fun _ => ⟨rfl, fun _ => funext fun _ => m.val ..⟩⟩, ⟨_, _, (h.le k).chart, isMove_same.j, (absurd · l)⟩]
  choose c e maps const late using this
  exact ⟨⟨⟨fun _ => .inl ⟨_, fun _ => rfl⟩, m.convex⟩, c, e, maps, Nat.hyperfilter_le_atTop (h.maps.mono fun k m => (late k m).2), m.bound⟩, fun k m => (late k m).1, const⟩

theorem exists_shift : ∃ e : Summit.Model.Shift A₀.model.line.self A.model.line.self (Prod.map ρ id),
    (∀ k, f.Maps (A₀.piece k) (A.piece k) → ∀ s, e.ring s k = UltraPower.map late (onLine (X := A.model) f.change.hom) (s k)) ∧
    (∀ a, e.ring (A₀.model.line.self.const a) = A.model.line.self.const a) ∧ ∀ (γ : GaussianFoundations.Laurent.Sym) s, e.ring (γ • s) = γ • e.ring s := by
  obtain ⟨g, eq, const⟩ := h.exists_hom m
  let _ : Variety.Consts A₀.model.line.k A.model.line.self.F := A.model.line.consts
  let _ : Variety.HasPoints A₀.model.line.k A.model.line.self.F := A.model.line.points
  refine ⟨g.line.shift A.model.line.self A₀.model.line.self.change ⟨(g.line.change · |>.hom), fun k a => ((g.line.change k).const a).trans
    (congrArg _ (by simpa [Summit.Model.EventualHom.line] using! const k a)), fun _ _ => rfl⟩, fun k l s => congrArg (UltraPower.map late · (s k)) ?_,
      Summit.Model.EventualHom.Extends.ring_const _, fun γ s => funext fun k => map_smul (UltraPower.map late _) γ (s k)⟩
  exact eq k l ▸ onLine_eq (X := A.model) (Line.Rational.lift_hom_emb _ _ (g.change k)) (Line.Rational.lift_x _ _ (g.change k))

theorem scales : A₀.model.line.Scales A.model.line (onLine (X := A.model) f.change.hom) (Prod.map ρ id) 1 :=
  have spec := onLine_spec (X := A.model) f.change.hom
  ⟨one_pos, fun a => ⟨a, .symm ((congrArg _ (const_compatibility A.model a).symm).trans ((spec.1 _).trans ((congrArg _ (m.const a)).trans (const_compatibility A.model a))))⟩,
    (h.exists_hom m).choose.line.weak, fun k => (h.each k).imp fun l maps => ⟨maps.exp.prodMap (.id ℚ),
      ⟨fun (φ : _ × ℚ) => (map_mul ..).trans (congrArg₂ (· * ·) (spec.2 φ.2) ((spec.1 _).trans (congrArg _ (maps.chart.x φ.1)))),
        ((A.model.slow l).tendsto_emb_image_sections.comp maps.base).congr fun _ => (image_comm spec.1).symm⟩,
      fun p (φ : _ × ℚ) => (congrArg (· + φ.2 * p.2) (m.val p.1 φ.1.1)).trans (one_mul _).symm⟩⟩

end EventuallyMapsCharts
end FormsAsCovers.Summit.Robustness.Whole
