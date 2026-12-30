import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.RationalPoints
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.GenericPoints.FlowExtension
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.GenericPoints.IndependentLimits

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Filter
variable {G : HaarGroup} {A : Base G}

theorem Flow.Pointed.exists_points {Φ : A.Flow} (h : Φ.Pointed) : ∃ (I : Type) (𝒰 : Ultrafilter I) (B : A.Over), Unbounded (𝒰 : Filter I) ∧
    (∃ (f : B.Hom (A.self.upow 𝒰)) (g : _), f.comp g = (A.self.upow 𝒰).id) ∧ ∃ (Ψ : B.Flow) (F : B.S.Ground) (z : ℕ → B.P),
      F.Pointed ∧ F.GroundLe B.v.toGround ∧ F.frames = B.v.frames ∧ F.Independent z ∧ ∀ n, Ψ.Fixes (z n) := by
  let l : Filter {x // Φ.Fixes x} := A.S.generic.comap (↑)
  have : l.NeBot := comap_neBot_iff_frequently.2 (Frequently.mono h fun x f => ⟨⟨x, f⟩, rfl⟩)
  have {Q : Type} (l : Filter Q) : Unbounded (l ×ˢ (atTop : Filter ℕ)) := .of_tendsto tendsto_snd
  obtain ⟨𝒰, S₁, e, u, emb, K, ind⟩ := A.S.exists_independent_limits (l := l ×ˢ (atTop : Filter ℕ)) (tendsto_comap.comp tendsto_fst)
  obtain ⟨_, S, e', -, -, K', gen⟩ := S₁.exists_independent_limits (l := S₁.generic ×ˢ (atTop : Filter ℕ)) tendsto_fst
  obtain ⟨_, big, gen, -⟩ := gen 0
  let E := e'.comp e
  let F := E.ground A.v.toGround
  let c := e'.emb.comp (A.const.upow 𝒰)
  have hc {ι : Type} [Finite ι] (X : A.k.Sub ι) : E.emb (A.const X) = c (udiag 𝒰 A.k X) := by simp [E, c, emb]
  have le : F.GroundLe (F.enlarge c.range _ c.rich_range) := F.le_enlarge _ (by
    rintro _ _ _ ⟨X, x, rfl⟩; obtain ⟨X, -, rfl⟩ := A.const_eq.le x; exact ⟨_, trivial, (hc X).symm⟩) _
  have p : F.Pointed := (E.isChange _).pointed A.pointed
  let w : S.Var := ⟨F.enlarge c.range le.const c.rich_range, _,
    (gen.anti big).anti ⟨c.range_le.2 fun _ _ _ => e'.emb.range_self _, fun _ ⟨_, m, r⟩ => ⟨_, e.mem (A.v.subset m), r⟩⟩⟩
  have : w.Pointed := le.pointed
  let B : A.Over := {
    k := FieldUltrapower 𝒰 A.k, Ω := _, P := _, S, v := w, const := c, const_eq := rfl, base := udiag 𝒰 A.k
    connected n := (A.connected n).imp fun _ H x p => have ⟨T, m, r, z⟩ := H x p
      ⟨_, ⟨T, m, rfl⟩, (E.width_eq (A.v.subset m)).trans r, by simp [E, K, K', z]⟩
    ground := { E.toHom A.v.toGround with const x := le.const ⟨_, x, rfl⟩ }
    ground_const := hc, frames_eq := rfl, bound_eq := E.bound_eq, nhd_eq := E.nhd_eq }
  obtain ⟨Ψ, const, frame⟩ := Φ.exists_over B (E.injOn_frames.mono A.v.subset) (fun s => (Φ.onConst s).upow 𝒰)
    (fun s X => SitedFieldEmbedding.uprod_udiag _ X) fun s Y => by
      obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq (𝒰 := 𝒰) Y
      choose X r using fun i => Φ.exists_onConst s (Y i)
      have : HasLim X := have ⟨_, c, o⟩ := HasLim.exists_on Y; .of_on c fun i => (Φ.onConst s).on_iff.1 (r i ▸ o i)
      exact ⟨ulim 𝒰 X, (SitedFieldEmbedding.uprod_ultralimit _ X).trans (by simp only [r])⟩
  refine ⟨_, 𝒰, B, u, ⟨⟨.id _, rfl⟩, ⟨.id _, rfl⟩, rfl⟩, Ψ, F, _, p, le, rfl, (ind.map_ext e').anti ⟨?_, ?_⟩, fun n => ?_⟩
  · rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨_, ⟨X, trivial, rfl⟩, rfl⟩
  · rintro _ ⟨T, m, rfl⟩; exact ⟨_, ⟨T, A.v.subset m, rfl⟩, rfl⟩
  have key {T} (m : T ∈ A.v.frames) (ψ) : ∃ X : _ → A.k.Sub Unit, HasLim X ∧ (∀ x, A.const (X x) = T.K (x n).1 ψ) ∧
      (B.ground.frame T).K (e'.pt fun x => (x n).1) ψ = B.const (ulim 𝒰 X) := by
    choose X _ r using fun x : ℕ → {x // Φ.Fixes x} × ℕ => A.const_eq.le ((x n).1.2.rational T m ψ)
    have r (x) : A.const (X x) = _ := r x
    have : HasLim X := .of_on T.countable fun x => A.const.on_iff.1 (r x ▸ T.on_K ..)
    exact ⟨X, this, r, (e'.K_eq (e.mem (A.v.subset m)) ..).trans (show _ = c (ulim 𝒰 X) by simp [c, K, r])⟩
  constructor
  · rintro _ ⟨T, m, rfl⟩ ψ
    obtain ⟨X, -, -, r⟩ := key m ψ
    exact ⟨_, trivial, r.symm⟩
  · rintro _ s ⟨T, m, rfl⟩ ψ
    obtain ⟨X, _, a, b⟩ := key m ψ
    obtain ⟨Y, _, a', b'⟩ := key ((Φ.hom s).mem m) (Real.exp s • ψ)
    obtain rfl : (fun x => Φ.onConst s (X x)) = Y := funext fun x => A.const.eq_iff.1 (by rw [const_onConst, a, a', (x n).1.2.map_K s m])
    rw [← frame s T m] at b'
    refine (congrArg _ b).trans ((const s _).trans (.trans ?_ b'.symm))
    exact B.const.eq_iff.2 (SitedFieldEmbedding.uprod_ultralimit (𝒰 := 𝒰) (fun _ => Φ.onConst s) X)

end SteinbergRankThree.Descent.Base
