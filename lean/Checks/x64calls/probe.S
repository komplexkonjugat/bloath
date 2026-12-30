/* Keep both argument classes and both result channels bit-exact. */
.text
.globl probe
.type probe,@function
probe:
    push %rbp
    push %rbx
    push %r12
    push %r13
    push %r14
    push %r15
    sub $24, %rsp
    mov %rsp, (%rsp)
    mov %edx, 8(%rsp)
    mov %rdi, %rax
    movq 24(%rsi), %xmm0
    movq 32(%rsi), %xmm1
    movq 40(%rsi), %xmm2
    movq 48(%rsi), %xmm3
    movq 56(%rsi), %xmm4
    mov 0(%rsi), %rdi
    mov 16(%rsi), %rdx
    mov 8(%rsi), %rsi
    mov $-11, %rbp
    mov $-22, %rbx
    mov $-33, %r12
    mov $-44, %r13
    mov $-55, %r14
    mov $-66, %r15
    call *%rax
    cmp %rsp, (%rsp)
    jne .Lbad
    cmp $-11, %rbp
    jne .Lbad
    cmp $-22, %rbx
    jne .Lbad
    cmp $-33, %r12
    jne .Lbad
    cmp $-44, %r13
    jne .Lbad
    cmp $-55, %r14
    jne .Lbad
    cmp $-66, %r15
    jne .Lbad
    cmpl $0, 8(%rsp)
    je .Ldone
    movq %xmm0, %rax
.Ldone:
    add $24, %rsp
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbx
    pop %rbp
    ret
.Lbad:
    ud2
.size probe,.-probe

.globl extrema
.type extrema,@function
extrema:
    vxorps %xmm0, %xmm0, %xmm0
    vmovq %rdi, %xmm1
    vmaxps %xmm1, %xmm0, %xmm2
    vmovd %xmm2, %eax
    mov %rax, (%rsi)
    vminps %xmm1, %xmm0, %xmm2
    vmovd %xmm2, %eax
    mov %rax, 8(%rsi)
    vmaxsd %xmm1, %xmm0, %xmm2
    vmovq %xmm2, 16(%rsi)
    vminsd %xmm1, %xmm0, %xmm2
    vmovq %xmm2, 24(%rsi)
    ret
.size extrema,.-extrema
.section .note.GNU-stack,"",@progbits
