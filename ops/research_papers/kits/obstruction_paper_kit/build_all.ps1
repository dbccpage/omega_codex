$dir = "c:\Users\a343o\source\repos\anomalon\omega_engine\research\published\obstruction_paper_kit"
cd $dir

$files = @(
    "..\000_primitive_axiomatics\000_Primitive_Axiomatics_v2_6",
    "..\000_primitive_axiomatics\000_Primitive_Axiomatics_Claim_Ledger",
    "..\000_projection_obstruction_for_factorized_states_nonlinear_dynamics_conditional_l1_diagn\001_Projection_Obstruction_v5_6",
    "..\000_projection_obstruction_for_factorized_states_nonlinear_dynamics_conditional_l1_diagn\001_Projection_Obstruction_Claim_Ledger"
)

foreach ($file in $files) {
    $in = "$file.md"
    $out_tex = "$file.tex"
    $out_dir = Split-Path $file -Parent
    $basename = Split-Path $file -Leaf

    Write-Host "Building TEX for $in..."
    pandoc --from=markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables `
      --include-in-header="obstruction_preamble.tex" `
      --lua-filter="breakcode.lua" `
      --highlight-style=tango `
      -V colorlinks=true -V linkcolor=oblink -V urlcolor=oblink -V citecolor=oblink `
      -V fontsize=11pt -s -o "$out_tex" "$in"

    Write-Host "Building PDF for $out_tex..."
    pdflatex -interaction=nonstopmode -output-directory="$out_dir" "$out_tex"
    pdflatex -interaction=nonstopmode -output-directory="$out_dir" "$out_tex"
}
Write-Host "Done!"
