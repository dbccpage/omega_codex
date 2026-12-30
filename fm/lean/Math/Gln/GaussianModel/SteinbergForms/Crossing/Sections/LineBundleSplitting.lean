import Gln.GaussianModel.SteinbergForms.Crossing.Sections.UniformSplitting
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Twigs Stage
open GaussianFoundations.Laurent (Op)

structure Fractions {K : Lin} [Tensor K] {σ ι : Type} [Fintype ι] (𝒜 : Lines K σ) (r : ℕ) (w ε : ℝ) (a : Op K) (c : ι → Op K) where
  U : Set Site
  (L E : 𝒜.Line)
  (y d h : Fin r → Op K)
  p : Fin r → ι → Op K
  on : On U a.graph ∧ ∀ o, On U (c o).graph
  off : Disjoint U (𝒜.sites L) ∧ Disjoint U (𝒜.sites E)
  isLine : 𝒜.IsLine (L * E)
  wide (s) : 𝒜.width L s = w
  narrow (s) : 𝒜.width E s ∈ Set.Ioc 0 ε
  gen {F f} : 𝒜.IsLine (L * F) → 1 ≤ 𝒜.width F → f ∈ 𝒜.Hom 1 (L * F) → ∃ z : Fin r → Op K, (∀ k, z k ∈ 𝒜.Hom 1 F) ∧ ∑ k, y k * z k = f
  lies (k) : On (𝒜.sites L) (y k).graph
  mem (k) : d k ∈ 𝒜.Hom 1 E ∧ ∀ o, p k o ∈ 𝒜.Hom 1 (L * E)
  nearly (k) : Nearly ε a c (y k) (d k) (p k) (h k)

theorem forms_mul_le {G : DimGroup} {X : Stage G Unit} [X.Rooted] {R : X.Roots} (𝒜 : R.base.Forms) {t e : X.Leaf} (d : Disjoint t.sites e.sites) :
    forms (t.ev * e.ev) (fun i => t.space i ⊓ e.space i) ≤ (Roots.forms 𝒜).Hom 1 ((Roots.forms 𝒜).of t.star * (Roots.forms 𝒜).of e.star) := by
  let s : X.Star Bool := ⟨(cond · t e), by rintro (_ | _) (_ | _) <;> simp [d, d.symm]⟩
  have eq : X.upGen s.down = X.upGen (t.star.down * e.star.down) := by
    rw [map_mul, ← s.down_spec.2, ← t.star.down_spec.2, ← e.star.down_spec.2]; simp [Star.gen, s, Leaf.star]
  convert (Roots.forms 𝒜).forms_le s using 2
  · ext1; simp [s]
  · ext1; simp [s]
  refine (𝒜.line_mul t.star.down_spec.1 e.star.down_spec.1 ?_).symm.trans (congrArg₂ 𝒜.line
    (Gen.ext (x := s.down) (y := t.star.down * e.star.down) (congrArg Gen.sites eq :) (up_injective.image_injective congr(($eq).ops))).symm (by simp [Star.width, s, Leaf.star]))
  rwa [← Star.sites_eq (Star.down_spec _).2, ← Star.sites_eq (Star.down_spec _).2, t.pad_star, e.pad_star]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var} {𝒱 : Ultrafilter ℕ}
  {free : (𝒱 : Filter ℕ) ≤ atTop} {B : Frame Ω G P} {w : ℝ} {l : Filter ℕ} {ψ : Cell G} {rel : ℕ → Ω.Sub Unit} {π : ℕ → Option (Option Unit) → Op Ω}

theorem Late.exists_projections (late : Late v.toGround w l B ψ rel) (i) : ∃ π, Projections v (sheaf B ψ (rel i)) π := by
  let A (o) := (sheaf B ψ (rel i)).space ⊓ part (sheaf B ψ (rel i)) (fun _ => v.pt) (fun _ => ψ) o
  have m (o) : v.field (A o) := Class.inf _ (v.const_le (Tuple.const_space _ late.within.mem)) (o.rec (v.const_le (late.const i)) fun _ => v.field_K (late.within.mem ()) ψ)
  choose π f idem e using fun o : Option _ => exists_idem (A := o.elim (A none ⊔ A (some ())) A) (Vars.single v).rich_field (o.rec (Class.sup _ (m _) (m _)) m)
  exact ⟨π, f, idem, fun _ => e _, by simp only [e]; rfl⟩

variable [S.Smooth] {R : (stageOf v free).Roots}

theorem Late.exists_fractions (late : Late v.toGround w l B ψ rel) (proj : ∀ i, Projections v (sheaf B ψ (rel i)) (π i)) {a : ℕ → _ → Op (stageOf v free).K}
    (up : ∀ i o, (stageOf v free).up (a i o) = limOp 𝒱 fun _ => 1 - π i o) : ∃ (R : (stageOf v free).Roots) (𝒜 : R.base.Forms) (r : ℕ),
      ∀ ε > 0, ∀ᶠ i in l, Nonempty (Fractions 𝒜.toLines r (w + 1) ε (a i none) (a i <| some ·)) := by
  obtain ⟨U, u, lies, on⟩ : ∃ U : Set Site, U.Countable ∧ (∀ i, (sheaf B ψ (rel i)).LiesOn U) ∧ ∀ i o, On U (π i o).graph := by
    obtain ⟨U, u, p⟩ := exists_on_family rel
    obtain ⟨V, c, q⟩ := exists_on_family fun x : _ × _ => (π x.1 x.2).graph
    exact ⟨_, B.countable.union (u.union c), fun i => ⟨fun _ => Set.subset_union_left, On.inr (On.inl (p i))⟩, fun i o => On.inr (On.inr (q (i, o)))⟩
  have big := (B.width_pos 0).trans_le (late.within.width () 0).2
  choose N Z' narrow d' C' using fun n => exists_charts v (root_pos (ι := Unit) n ()) u
  replace C' (n) := (C' n).some
  have all := u.union (Set.countable_iUnion (C' · |>.countable))
  obtain ⟨T, Z, wide, d, ⟨C⟩⟩ := exists_charts v (Width.pos_const.2 (add_pos big one_pos)) all
  let R : (stageOf v free).Roots := ⟨fun n => (C' n).root free, fun n => funext fun _ => narrow n⟩
  obtain ⟨𝒜⟩ := R.base.nonempty_forms
  have sub (n) : U ∪ Z' n ⊆ U ∪ ⋃ n, Z' n := Set.union_subset_union_right _ (Set.subset_iUnion ..)
  let Q (n i α) := ∀ y ∈ sec v.const (C.gen α) T.space, On (U ∪ Z' n)ᶜ y.graph → ∀ᶠ γ in G.thin,
    Good v (1 / (n + 1 : ℝ)) (π i) y (sec v.const ((C' n).gen γ) (N n).space) (sec v.const (C.gen α * (C' n).gen γ) (T.space ⊓ (N n).space))
  have thin : ∀ᶠ α in (stageOf v free).thin, ∀ n i, (∀ᶠ α in G.thin, Q n i α) → ∀ᶠ k in 𝒱, Q n i (α k ()) :=
    eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun i => eventually_imp_distrib_left.2 fun h =>
      ((stageOf v free).eventually_thin (p := fun _ α => Q n i (α ()))).1 (.of_forall fun _ => (tendsto_eval_pi _ ()).eventually h)
  obtain ⟨α, fine, thin⟩ := (((stageOf v free).frequently_thin (p := fun i α => (stageOf v free).Fine i T.width (α ())) fun i =>
    ((tendsto_eval_pi _ ()).eventually ((stageOf v free).eventually_fine i T.width_pos)).frequently).and_eventually thin).exists
  obtain ⟨t, g, off⟩ := C.exists_leaf fine all d
  obtain ⟨r, y, my, gen⟩ := 𝒜.exists_sum t.star.down_spec.1 (δ := 1) fun _ => one_pos
  have sites (t : (stageOf v free).Leaf) : 𝒜.sites (𝒜.line t.star.down t.star.width) = t.sites := ((Roots.forms 𝒜).sites_of t.star).trans (by rw [t.pad_star])
  have width (t : (stageOf v free).Leaf) (s) : 𝒜.width (𝒜.line t.star.down t.star.width) s = t.width s.2 := by simp [𝒜.width_line, Star.width, Leaf.star]
  replace my (k) := Star.up_mem t.star.down_spec.2 (my k)
  refine ⟨R, 𝒜, r, fun ε pos => ?_⟩
  obtain ⟨n, small⟩ := exists_nat_one_div_lt pos
  filter_upwards [late.eventually_good (Roots.forms 𝒜) C (C' n) (n := n) rfl u lies proj on (d.mono_left (sub n)) (d' n) (by simp [wide]) (Nat.one_div_pos_of_nat (n := n))] with i good
  choose x mx ex using fun k => Pad.exists_off (P := t.toPad) (t.pad_star ▸ t.star.mem_forms (my k)) all off (On.compl (t.pad_star ▸ Star.on (my k)) off) t.on_space
  choose γ fine h using fun j => (((stageOf v free).eventually_fine j (N n).width_pos).and (eventually_imp_distrib_left.2 fun q : Q n i (α j ()) =>
    eventually_all.2 fun k => q (x k j) ((g.sec_eq j).le (mx k j).1) (On.mono (mx k j).2 (Set.compl_subset_compl.2 (sub n))))).exists
  obtain ⟨e, ge, de⟩ := (C' n).exists_leaf fine (u.union t.countable) ((d' n).union_left (off.mono_left (Set.subset_union_right.trans (sub n))).symm)
  rw [Set.disjoint_union_left] at de
  have key (k j) : ∃ d ∈ sec v.const (e.ev j) (e.space j), ∃ p h, (∀ o, p o ∈ sec v.const (t.ev j * e.ev j) (t.space j ⊓ e.space j)) ∧ v.field (Op.graph h) ∧
      (Q n i (α j ()) → Nearly (1 / (n + 1 : ℝ)) (1 - π i none) (1 - π i <| some ·) (x k j) d p h) := by
    rw [ge.sec_eq, g.sec_mul ge de.2 (d.mono_left (Set.subset_union_right.trans (sub n))).symm]
    by_cases q : Q n i (α j ())
    · obtain ⟨d, m, p, s, a, b, c⟩ := h j q k; exact ⟨d, m, p, s, a, b, fun _ => c⟩
    · exact ⟨0, zero_mem _, 0, 0, fun _ => zero_mem _, op_zero, fun h => (q h).elim⟩
  choose c mc p s mp ms near using key
  choose c' mc' ec using fun k => (Roots.forms 𝒜).forms_le e.star (x := limOp 𝒱 (c k)) (by rw [e.pad_star]; exact mem_forms.2 ⟨c k, mc k, rfl⟩)
  choose p' mp' ep using fun k o => forms_mul_le 𝒜 de.2 (mem_forms.2 ⟨(p k · o), (mp k · o), rfl⟩)
  choose s' es using fun k => exists_up (X := stageOf v free) (z := limOp 𝒱 (s k)) (graph_limOp (s k) ▸ SubField.uprod_ultralimit (.of_forall (ms k)))
  refine ⟨U, _, 𝒜.line e.star.down e.star.width, y, c', s', p', ?_, ⟨sites t ▸ off.mono_left Set.subset_union_left, sites e ▸ de.1⟩,
    𝒜.isLine_mul.2 ⟨𝒜.isLine t.star.down_spec.1, 𝒜.isLine e.star.down_spec.1, by simpa only [sites] using de.2⟩, fun s => by rw [width, g.width, wide],
    fun s => by rw [width, ge.width, narrow]; exact ⟨Nat.one_div_pos_of_nat, small.le⟩, fun l w => (gen _ l w).2 _,
    fun k => by have := Star.on (my k); rw [t.pad_star] at this; rw [sites]; simpa using this, fun k => ⟨mc' k, mp' k⟩, fun k => (Nearly.map_iff (stageOf v free).up fun _ => norm_push ..).1 ?_⟩
  · have (o : _) : On U (a i o).graph := by simpa [← up] using on_limOp (𝒰 := 𝒱) (x := fun _ => 1 - π i o) (U := U) (.of_forall fun _ => (ops (On U)).sub_mem (one_mem _) (on i o))
    exact ⟨this _, fun _ => this _⟩
  have near := (thin n i good).mono (near k)
  have ec : (stageOf v free).up (c' k) = limOp 𝒱 (c k) := ec k
  have ep (o) : (stageOf v free).up (p' k o) = limOp 𝒱 (p k · o) := ep k o
  simp only [up, ec, ep, es, ← ex]
  refine ⟨ge_of_tendsto (tendsto_norm_limOp _) (near.mono fun _ h => by linarith [h.unit]), fun o => ?_, ?_⟩
  · exact (congrArg _ (map_mul ..)).ge.trans (le_of_tendsto (tendsto_norm_limOp _) (near.mono fun _ h => (h.into o).trans small.le))
  · refine le_of_eq_of_le ?_ (le_of_tendsto (tendsto_norm_limOp (𝒰 := 𝒱) (x k * c k - ∑ o, (p k · o) - s k * (fun _ => 1 - π i none) * c k))
      (near.mono fun _ h => le_of_eq_of_le (by simp) (h.fixes.trans small.le)))
    simp only [map_mul, map_sub, map_sum]

end SteinbergForms.Sections
